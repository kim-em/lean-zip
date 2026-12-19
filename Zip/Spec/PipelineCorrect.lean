import Zip.Spec.PipelineSlow

namespace Zip.Native.Pipeline.Decoder
open InflateBuf HuffTree Hot
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable (D : Decoder)

theorem run_error (steps : Array UInt32) (hs : steps.size = 2048)
    {pos cnt : USize} {bits : UInt64} {a : ByteArray} {p : USize} {msg : String}
    (cached' : (if cnt ≥ 12 then lookup steps 2047 bits else lookup steps 2047
      (wideRefillU D.data pos bits cnt D.hd).bitBuf) = lookup steps 2047
        (wideRefillU D.data pos bits cnt D.hd).bitBuf)
    (room : p.toNat + 299 ≤ a.size)
    (hc : ¬ (wideRefillU D.data pos bits cnt D.hd).cnt < 48)
    (tag : lookup steps 2047 (wideRefillU D.data pos bits cnt D.hd).bitBuf >>> 30 ≠ 0)
    (err : whole a p (lookup steps 2047 (wideRefillU D.data pos bits cnt D.hd).bitBuf)
      (wideRefillU D.data pos bits cnt D.hd).bitBuf room = .error msg) :
    D.resumeWith steps hs a.size pos bits cnt a p = .error msg := by
  rw [resumeWith,fusedLoop.eq_1,dite_eq_left room]
  simp (config := {decide := true}) only [hc, ↓reduceIte, Bool.and_eq_true, true_and,
    decide_eq_true_eq, readMain_lookup _ hs, cached', bne_iff_ne, err]
  rw [ite_eq_left tag]
  rfl

theorem dispatch (t : D.Tables) {pos cnt : USize} {bits : UInt64} {k av : Nat}
    {a : ByteArray} {p : USize} (h : WideBufCorr D.data k pos.toNat bits cnt.toNat av)
    (ha : a.size < USize.size) (hc : 26 ≤ cnt.toNat) (room : p.toNat + 299 ≤ a.size)
    (tag : D.code bits >>> 30 ≠ 0) :
    let e := D.code bits
    let u := cost e
    u.toNat ≤ 24 ∧
    ((∃ msg, whole a p e bits room = .error msg ∧ observe (D.ref pos.toNat bits cnt.toNat a p) = none) ∨
     ∃ out q, whole a p e bits room = .ok (out,q) ∧ out.size = a.size ∧
      p.toNat < q.toNat ∧ q.toNat ≤ out.size ∧
      WideBufCorr D.data (k+u.toNat) pos.toNat (bits >>> u.toUInt64) (cnt-u).toNat (av-u.toNat) ∧
      observe (D.ref pos.toNat bits cnt.toNat a p) =
        observe (D.ref pos.toNat (bits >>> u.toUInt64) (cnt-u).toNat out q)) := by
  obtain ⟨hb,action⟩ := D.whole_effect t h ha hc room tag
  have hu : (cost (D.code bits)).toNat = (D.code bits &&& 31).toNat := UInt32.toNat_toUSize _
  refine ⟨hu.symm ▸ hb,?_⟩
  rcases action with ⟨out,q,he,hs,hp,hq,_,hle,hc',eq⟩|⟨⟨msg,err⟩,fail⟩
  · refine .inr ⟨out,q,he,hs,hp,hq,?_⟩
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq hu) hle)),
      shift_cast hu, hu]
    exact ⟨hc',eq⟩
  · exact .inl ⟨msg,err,fail⟩

theorem loop (t : D.Tables) (pos cnt : USize) (bits : UInt64) (a : ByteArray)
    (p : USize) (k av : Nat) (h : WideBufCorr D.data k pos.toNat bits cnt.toNat av)
    (ha : a.size < USize.size) (hp : p.toNat ≤ a.size) :
    observe (D.run pos bits cnt a p) = observe (D.ref pos.toNat bits cnt.toNat a p) := by
  induction hn : a.size - p.toNat using Nat.strongRecOn generalizing pos cnt bits a p k av with
  | ind n ih =>
    have same := Same.refl hp
    by_cases room : p.toNat + 299 ≤ a.size
    case neg =>
      rw [← D.kim_ref h]
      exact cold_exit _ _ _ _ _ _ _ _ _ _ _ ha same room D.v h D.table #[] D.size 2047 _
    let r := wideRefillU D.data pos bits cnt D.hd
    by_cases enough : r.cnt < 48
    case pos =>
      rw [← D.kim_ref h]
      exact input_exit _ _ _ _ _ _ _ _ _ _ _ ha same enough D.v h D.table #[] D.size 2047 _
    have hc : 48 ≤ r.cnt.toNat := by
      have := USize.le_iff_toNat_le.mp (USize.not_lt.mp enough)
      rwa [USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 48 < 2^32) USize.le_size)] at this
    obtain ⟨av',hr⟩ := wideRefillU_corr pos cnt D.hd h
    rw [D.ref_same h hr]
    by_cases tag : D.code r.bitBuf >>> 30 = 0
    · have smaller : D.Smaller (a.size-p.toNat) := by
        intro x y z o i l m corr hsz hi dec
        exact ih _ (by omega : o.size-i.toNat < n) _ _ _ _ _ _ _ corr hsz hi rfl
      exact (congrArg observe (D.run_slow D.table D.size (D.cached h hc) room enough tag
        (D.slow_code t _ r.cnt.toNat (by omega) tag))).trans (D.slow_ok hr ha room hc smaller)
    obtain ⟨hu,first⟩ := D.dispatch t hr ha (by change 26 ≤ r.cnt.toNat; omega) room tag
    rcases first with ⟨msg,err,fail⟩|⟨out,q,ok,sz,gt,le,h1,eq1⟩
    · rw [fail]
      exact congrArg observe (D.run_error D.table D.size (D.cached h hc) room enough tag err)
    let u := cost (D.code r.bitBuf)
    let rest := r.bitBuf >>> u.toUInt64
    have firstIH := ih (out.size - q.toNat) (by omega) r.pos (r.cnt-u) rest out q
      _ _ h1 (by omega) le rfl
    rw [eq1]
    unfold run code
    rw [D.run_whole D.table D.size (D.cached h hc) room enough tag ok]
    dsimp only
    split
    case isFalse =>
      rw [← sz]
      exact firstIH
    case isTrue guard =>
      split
      case isFalse =>
        rw [← sz]
        exact firstIH
      case isTrue room' =>
        have hcnt : 26 ≤ (r.cnt-u).toNat := by
          have h50 : (50:USize) ≤ r.cnt := guard.2
          rw [USize.le_iff_toNat_le,USize.toNat_ofNat_of_lt
            (Nat.lt_of_lt_of_le (by decide : 50 < 2^32) USize.le_size)] at h50
          change u.toNat ≤ 24 at hu
          rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]
          omega
        obtain ⟨_,second⟩ := D.dispatch t h1 (by omega) hcnt room' guard.1
        rcases second with ⟨msg,err,fail⟩|⟨out',q',ok',sz',gt',le',h2,eq2⟩
        · unfold code at err fail
          rw [err,fail]; rfl
        have lastIH := ih (out'.size - q'.toNat) (by omega) r.pos (r.cnt-u-cost (D.code rest))
          (rest >>> (cost (D.code rest)).toUInt64) out' q' _ _ h2 (by omega) le' rfl
        unfold code at eq2 ok'
        rw [eq2,ok']
        simp only [bind, Except.bind]
        rw [← sz, ← sz']
        exact lastIH

/-- Full hot-loop simulation, including failures. All initial and intermediate
states may differ beyond the committed prefix. -/
theorem equivalent (t : D.Tables) (pos cnt : USize) (bits : UInt64) (a b : ByteArray)
    (p : USize) (k av : Nat) (h : WideBufCorr D.data k pos.toNat bits cnt.toNat av)
    (ha : a.size < USize.size) (same : Same p.toNat a b) :
    observe (D.run pos bits cnt a p) = observe (D.kim pos bits cnt b p) := by
  rw [D.loop t pos cnt bits a p k av h ha same.room,D.kim_ref h]
  exact resume _ _ _ _ _ _ _ _ _ _ _ ha (by
    rw [toUSize_toNat_of_lt (Nat.lt_of_le_of_lt h.posLe D.hd)]; exact h.posLe) same

end Zip.Native.Pipeline.Decoder

namespace Zip.Native.Pipeline
open InflateBuf HuffTree Hot Inflate

abbrev built (lens : Array UInt8) :=
  buildTreeFreeWithCount lens (countLengthsFast lens 15) 15

theorem production (ll dl : Array UInt8)
    (vl : Huffman.Spec.ValidLengths (ll.toList.map UInt8.toNat) 15)
    (vd : Huffman.Spec.ValidLengths (dl.toList.map UInt8.toNat) 15)
    (bl : ll.size ≤ UInt16.size) (bd : dl.size ≤ UInt16.size)
    (data : ByteArray) (hd : data.size < USize.size)
    (pos : USize) (bits : UInt64) (cnt : USize) (a b : ByteArray) (p : USize)
    (k av : Nat) (h : WideBufCorr data k pos.toNat bits cnt.toNat av)
    (ha : a.size < USize.size) (same : Same p.toNat a b) :
    let lt := built ll
    let dt := built dl
    let steps := buildSteps lt.1 dt.1 lt.2 11
    let hl := buildTreeFreeWithCount_size ll (countLengthsFast ll 15) 15
    observe (fusedLoop steps #[] 2047 (lookup steps 2047 bits) (fun _ => table_size _ _ _)
      lt.1 dt.1 lt.2 dt.2 data a.size pos bits cnt hd hl a p) =
    observe (goCurUW lt.1 dt.1 lt.2 dt.2 15 data b.size pos bits cnt hd hl b p) := by
  let d : Decoder := ⟨(built ll).1,(built dl).1,(built ll).2,(built dl).2,data,hd,
    buildTreeFreeWithCount_size ll _ 15,
    ⟨treeFree_len_le ll vl bl,
     fun _ _ _ _ _ _ he => treeFree_decode_used_le ll vl bl he,
     fun _ _ _ _ _ _ he => treeFree_decode_used_le dl vd bd he⟩⟩
  have tbl : d.Tables := ⟨stable_treeFree ll vl bl,stable_treeFree dl vd bd,long_treeFree ll vl bl⟩
  exact d.equivalent tbl pos cnt bits a b p k av h ha same

end Zip.Native.Pipeline

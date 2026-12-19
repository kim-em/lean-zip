import Zip.Spec.PipelineAdvance
namespace Zip.Native.Pipeline
open InflateBuf HuffTree Hot

theorem Literal.tag_bound {t ld b c e} (h : Literal t ld b c e) :
    e >>> 30 ≠ 0 ∧ (e &&& 31).toNat ≤ 11 := by
  cases h with
  | one _ _ _ _ hn _ tag used _ => rw [tag, used]; exact ⟨by decide,hn⟩
  | two _ _ _ _ _ _ _ _ hn _ _ tag used _ _ => rw [tag, used]; exact ⟨by decide,hn⟩

namespace Decoder
variable (D : Decoder)

def table := buildSteps D.lit D.dist D.ld 11
theorem size : D.table.size = 2048 := table_size _ _ _
def code (b : UInt64) := lookup D.table 2047 b
def run (pos : USize) (bits : UInt64) (cnt : USize) (a : ByteArray) (p : USize) :=
  fusedLoop D.table #[] 2047 (D.code bits) (fun _ => D.size) D.lit D.dist D.ld D.dd
    D.data a.size pos bits cnt D.hd D.hl a p

def kim (pos : USize) (bits : UInt64) (cnt : USize) (a : ByteArray) (p : USize) :=
  goCurUW D.lit D.dist D.ld D.dd 15 D.data a.size pos bits cnt D.hd D.hl a p

theorem kim_ref {pos cnt : USize} {bits : UInt64} {k av : Nat}
    (h : WideBufCorr D.data k pos.toNat bits cnt.toNat av) (a : ByteArray) (p : USize) :
    D.kim pos bits cnt a p = D.ref pos.toNat bits cnt.toNat a p := by
  rw [kim, goCurUW_eq _ _ _ _ _ _ _ _ D.v.root D.v.first D.v.second _ _ _ _ _ _ _ h
    (Nat.le_refl _), goCurU_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.le_refl _), ref,
    show pos.toNat.toUSize = pos from USize.ofNat_toNat,
    show cnt.toNat.toUSize = cnt from USize.ofNat_toNat]

def ShortOnly : Prop := Stable D.lit ∧ ∀ i, i < 2048 →
  D.lit.lenAt i ≠ 0 ∧ D.lit.symAt i ≤ 256

theorem classify (short : D.ShortOnly) (b : UInt64) (cnt : Nat) (hc : 11 ≤ cnt) :
    Literal D.lit D.ld b cnt (D.code b) ∨
    (unpackLen (D.lit.entryAt (idx b)) ≠ 0 ∧ unpackSym (D.lit.entryAt (idx b)) = 256 ∧
      D.code b = 0) := by
  have hi : idx b < 2048 := by
    rw [idx, UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  obtain ⟨hp,hx⟩ := short.2 _ hi
  rw [code, table, lookup_eq]
  by_cases h : D.lit.symAt (idx b) = 256
  · rw [DecodeTable.symAt_eq_unpackSym_entryAt] at h
    rw [DecodeTable.lenAt_eq_unpackLen_entryAt] at hp
    exact .inr ⟨hp,h,root_step_eob _ _ _ b hp h⟩
  · exact .inl (literal_slot _ _ _ short.1 _ _ hc hp (D.v.root b) (UInt16.lt_of_le_of_ne hx h))

def cost (e : UInt32) := (e &&& 31).toUSize

theorem step {pos cnt : USize} {bits : UInt64} {k av : Nat}
    {a : ByteArray} {p : USize}
    (h : WideBufCorr D.data k pos.toNat bits cnt.toNat av) (ha : a.size < USize.size)
    (hc : 26 ≤ cnt.toNat) (room : p.toNat + 299 ≤ a.size)
    (lit : Literal D.lit D.ld bits cnt.toNat (D.code bits)) :
    let e := D.code bits
    let u := cost e
    ∃ out q, whole a p e bits room = .ok (out,q) ∧ out.size = a.size ∧
      p.toNat < q.toNat ∧ q.toNat ≤ out.size ∧
      WideBufCorr D.data (k+u.toNat) pos.toNat (bits >>> u.toUInt64) (cnt-u).toNat (av-u.toNat) ∧
      observe (D.ref pos.toNat bits cnt.toNat a p) =
        observe (D.ref pos.toNat (bits >>> u.toUInt64) (cnt-u).toNat out q) := by
  obtain ⟨out,q,he,hs,hp,hq,_,hle,hc',eq⟩ := D.literal_advance h ha hc room _ lit
  let u := cost (D.code bits)
  have hu : u.toNat = (D.code bits &&& 31).toNat := UInt32.toNat_toUSize _
  have hw : u.toUInt64 = (D.code bits &&& 31).toNat.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [USize.toNat_toUInt64, hu]
    have := lit.tag_bound.2
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  refine ⟨out,q,he,hs,hp,hq,?_⟩
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rwa [hu] : u.toNat ≤ cnt.toNat)), hw, hu]
  exact ⟨hc',eq⟩

theorem cached {pos cnt : USize} {bits : UInt64} {k av : Nat}
    (h : WideBufCorr D.data k pos.toNat bits cnt.toNat av)
    (hc : 48 ≤ (wideRefillU D.data pos bits cnt D.hd).cnt.toNat) :
    (if cnt ≥ 12 then D.code bits else D.code (wideRefillU D.data pos bits cnt D.hd).bitBuf) =
      D.code (wideRefillU D.data pos bits cnt D.hd).bitBuf := by
  split
  · rename_i hn
    obtain ⟨_,hw⟩ := wideRefillU_corr pos cnt D.hd h
    have hm := USize.le_iff_toNat_le.mp hn
    rw [USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 12 < 2^32) USize.le_size)] at hm
    simp only [code, ← readMain_lookup _ D.size]
    exact cache_valid h hw (by omega) (by omega) _ _
  · rfl

set_option maxRecDepth 4096
theorem run_whole (steps : Array UInt32) (hs : steps.size = 2048) {pos cnt : USize} {bits : UInt64}
    {a out : ByteArray} {p q : USize}
    (cached' : (if cnt ≥ 12 then lookup steps 2047 bits else lookup steps 2047
      (wideRefillU D.data pos bits cnt D.hd).bitBuf) = lookup steps 2047
        (wideRefillU D.data pos bits cnt D.hd).bitBuf)
    (room : p.toNat + 299 ≤ a.size)
    (hc : ¬ (wideRefillU D.data pos bits cnt D.hd).cnt < 48)
    (tag : lookup steps 2047 (wideRefillU D.data pos bits cnt D.hd).bitBuf >>> 30 ≠ 0)
    (ok : whole a p (lookup steps 2047 (wideRefillU D.data pos bits cnt D.hd).bitBuf)
      (wideRefillU D.data pos bits cnt D.hd).bitBuf room = .ok (out,q)) :
    let r := wideRefillU D.data pos bits cnt D.hd
    let u := cost (lookup steps 2047 r.bitBuf)
    let rest := r.bitBuf >>> u.toUInt64
    let second := lookup steps 2047 rest
    fusedLoop steps #[] 2047 (lookup steps 2047 bits) (fun _ => hs)
      D.lit D.dist D.ld D.dd D.data a.size pos bits cnt D.hd D.hl a p =
      if second >>> 30 ≠ 0 ∧ r.cnt ≥ 50 then
        if hr : q.toNat + 299 ≤ out.size then do
          let (out',q') ← whole out q second rest hr
          let v := cost second
          fusedLoop steps #[] 2047 (lookup steps 2047 (rest >>> v.toUInt64)) (fun _ => hs)
            D.lit D.dist D.ld D.dd D.data a.size r.pos (rest >>> v.toUInt64)
            (r.cnt-u-v) D.hd D.hl out' q'
        else fusedLoop steps #[] 2047 second (fun _ => hs) D.lit D.dist D.ld D.dd
          D.data a.size r.pos rest (r.cnt-u) D.hd D.hl out q
      else fusedLoop steps #[] 2047 second (fun _ => hs) D.lit D.dist D.ld D.dd
          D.data a.size r.pos rest (r.cnt-u) D.hd D.hl out q := by
  rw [fusedLoop.eq_1, dite_eq_left room]
  simp (config := {decide := true}) only [hc, ↓reduceIte, Bool.and_eq_true, true_and,
    decide_eq_true_eq, readMain_lookup _ hs, cached', bne_iff_ne, ok,
    Bool.or_eq_true, false_or, cost]
  rw [ite_eq_left tag]
  rfl

set_option maxHeartbeats 2500000

theorem short_loop (short : D.ShortOnly) (pos cnt : USize) (bits : UInt64) (a : ByteArray)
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
    rcases D.classify short r.bitBuf r.cnt.toNat (by omega) with first|⟨hl,he,_⟩
    case inr =>
      rw [← D.kim_ref h]
      exact root_end _ _ _ _ _ _ _ _ _ _ _ ha same D.v h hl he
    obtain ⟨out,q,ok,sz,gt,le,h1,eq1⟩ := D.step hr ha (by change 26 ≤ r.cnt.toNat; omega) room first
    let u := cost (D.code r.bitBuf)
    let rest := r.bitBuf >>> u.toUInt64
    have firstIH := ih (out.size - q.toNat) (by omega) r.pos (r.cnt-u) rest out q
      _ _ h1 (by omega) le rfl
    rw [D.ref_same h hr, eq1]
    unfold run code
    rw [D.run_whole D.table D.size (D.cached h hc) room enough first.tag_bound.1 ok]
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
          have hu : u.toNat ≤ 11 := by
            rw [show u.toNat = (D.code r.bitBuf &&& 31).toNat from UInt32.toNat_toUSize _]
            exact first.tag_bound.2
          rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]
          omega
        rcases D.classify short rest (r.cnt-u).toNat (by omega) with second|⟨_,_,zero⟩
        case inr =>
          apply False.elim
          apply guard.1
          change D.code rest >>> 30 = 0
          rw [zero]; decide
        obtain ⟨out',q',ok',sz',gt',le',h2,eq2⟩ := D.step h1 (by omega) hcnt room' second
        have lastIH := ih (out'.size - q'.toNat) (by omega) r.pos (r.cnt-u-cost (D.code rest))
          (rest >>> (cost (D.code rest)).toUInt64) out' q' _ _ h2 (by omega) le' rfl
        unfold code at eq2
        rw [eq2]
        unfold code at ok'
        rw [ok']
        simp only [bind, Except.bind]
        rw [← sz, ← sz']
        exact lastIH

theorem short_equivalence (short : D.ShortOnly) (pos cnt : USize) (bits : UInt64)
    (a : ByteArray) (p : USize) (k av : Nat)
    (h : WideBufCorr D.data k pos.toNat bits cnt.toNat av)
    (ha : a.size < USize.size) (hp : p.toNat ≤ a.size) :
    observe (D.run pos bits cnt a p) = observe (D.kim pos bits cnt a p) := by
  rw [D.kim_ref h]
  exact D.short_loop short _ _ _ _ _ _ _ h ha hp

end Decoder
end Zip.Native.Pipeline

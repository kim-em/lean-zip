import Zip.Spec.PipelineClassify
namespace Zip.Native.Pipeline.Decoder
open InflateBuf HuffTree Hot Inflate

variable (D : Decoder)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def back (b : UInt64) (pk : UInt32) := b >>> (cost pk).toUInt64

def resumeWith (steps : Array UInt32) (hs : steps.size = 2048) (cap : Nat)
    (pos : USize) (b : UInt64) (c : USize) (a : ByteArray) (p : USize) :=
  fusedLoop steps #[] 2047 (lookup steps 2047 b) (fun _ => hs)
    D.lit D.dist D.ld D.dd D.data cap pos b c D.hd D.hl a p

def slow (steps : Array UInt32) (hs : steps.size = 2048) (pos : USize) (b : UInt64)
    (c : USize) (a : ByteArray) (p : USize) (room : p.toNat+299 ≤ a.size) : Result :=
  let le := resolve D.lit D.ld b
  let pk := mainPack le
  if pk = 0 then
    let u := (unpackLen le).toUSize
    if u ≠ 0 ∧ unpackSym le < 256 then
      D.resumeWith steps hs a.size pos (b >>> u.toUInt64) (c-u)
        (a.uset p (unpackSym le).toUInt8 (by omega)) (p+1)
    else D.kim pos b c a p
  else
    let ds := back b pk
    let de := backPack (resolve D.dist D.dd ds)
    if de = 0 then D.kim pos b c a p
    else
      let distance := value de ds
      let length := value pk b
      if distance > p then .error "Inflate: distance exceeds cursor"
      else D.resumeWith steps hs a.size pos (back ds de) (c-cost pk-cost de)
        (copyRun a p distance length room) (p+length)

theorem run_slow (steps : Array UInt32) (hs : steps.size = 2048)
    {pos cnt : USize} {bits : UInt64} {a : ByteArray} {p : USize}
    (cached' : (if cnt ≥ 12 then lookup steps 2047 bits else lookup steps 2047
      (wideRefillU D.data pos bits cnt D.hd).bitBuf) = lookup steps 2047
        (wideRefillU D.data pos bits cnt D.hd).bitBuf)
    (room : p.toNat + 299 ≤ a.size)
    (hc : ¬ (wideRefillU D.data pos bits cnt D.hd).cnt < 48)
    (tag : lookup steps 2047 (wideRefillU D.data pos bits cnt D.hd).bitBuf >>> 30 = 0)
    (pk : let b := (wideRefillU D.data pos bits cnt D.hd).bitBuf
          (if lookup steps 2047 b != 0 then lookup steps 2047 b else mainPack (resolve D.lit D.ld b)) =
            mainPack (resolve D.lit D.ld b)) :
    let r := wideRefillU D.data pos bits cnt D.hd
    D.resumeWith steps hs a.size pos bits cnt a p = D.slow steps hs r.pos r.bitBuf r.cnt a p room := by
  dsimp only at pk
  rw [resumeWith, fusedLoop.eq_1, dite_eq_left room]
  simp (config := {decide := true}) only [hc, ↓reduceIte, Bool.and_eq_true, true_and,
    decide_eq_true_eq, readMain_lookup _ hs, cached',tag]
  unfold mainPack at pk
  rw [pk]
  simp (config := {decide := true}) only [slow, back, resumeWith, kim, mainPack, backPack, value,
    cost, width, extra, beq_iff_eq, bne_iff_ne]
  rfl

theorem shift_cast {u : USize} {n : Nat} (he : u.toNat = n) :
    u.toUInt64 = n.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [USize.toNat_toUInt64, Nat.toUInt64, UInt64.toNat_ofNat', ← he, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (USize.toNat_lt_two_pow_numBits u)
    (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h|h <;> omega))

theorem split_reads (b : UInt64) (c : Nat) (hc : 48 ≤ c)
    (pk de : UInt32) (ep : pk = mainPack (resolve D.lit D.ld b))
    (ed : de = backPack (resolve D.dist D.dd (back b pk)))
    (hp : pk ≠ 0) (hd : de ≠ 0) :
    ∃ r : Match, r.Reads D b c ∧ pk = r.splitCode ∧ de = r.backCode := by
  let le := resolve D.lit D.ld b
  let ds := back b pk
  let re := resolve D.dist D.dd ds
  have nl := resolve_bound _ _ D.v.first b
  have nd := resolve_bound _ _ D.v.second ds
  have h1 : ¬ ((unpackLen le).toUInt32 == 0 || decide (unpackSym le ≤ 256) ||
      decide (unpackSym le > 285)) = true := by
    intro ht; apply hp; rw [ep]; unfold mainPack; dsimp only; rw [ite_eq_left ht]
  have h2 : ¬ ((unpackLen re).toUInt32 == 0 || decide ((unpackSym re).toNat ≥ 30)) = true := by
    intro ht; apply hd; rw [ed]; unfold backPack; dsimp only; rw [ite_eq_left ht]
  have eqd : de = packHalf distBase[(unpackSym re).toNat]!.toUInt32
      distExtra[(unpackSym re).toNat]!.toUInt32 (unpackLen re).toUInt32 := by
    rw [ed]; unfold backPack; dsimp only; rw [ite_eq_right h2]; rfl
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, gt_iff_lt,
    UInt16.le_iff_toNat_le,UInt16.lt_iff_toNat_lt,← UInt32.toNat_inj,
    UInt32.toNat_zero, UInt8.toNat_toUInt32] at h1 h2
  have lo : 257 ≤ (unpackSym le).toNat := by
    have hh : ¬ (unpackSym le).toNat ≤ 256 := h1.1.2; omega
  have hi : (unpackSym le).toNat ≤ 285 := Nat.le_of_not_gt h1.2
  have hn : 0 < (unpackLen le).toNat := Nat.pos_of_ne_zero h1.1.1
  have hm : 0 < (unpackLen re).toNat := Nat.pos_of_ne_zero h2.1
  let r : Match := ⟨unpackSym le, unpackSym re, (unpackLen le).toNat, (unpackLen re).toNat,
    lo,hi,Nat.lt_of_not_ge h2.2,hn,hm,nl,nd⟩
  have hpk : pk = r.splitCode := by
    rw [ep,pack_main _ hn lo hi]
    have eq : r.n.toUInt32 = (unpackLen le).toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [Nat.toUInt32, UInt32.toNat_ofNat', UInt8.toNat_toUInt32,Nat.mod_eq_of_lt
        (by have := r.ln; omega)]
    rw [Match.splitCode,eq]; rfl
  have hde : de = r.backCode := by
    have eq : r.m.toUInt32 = (unpackLen re).toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [Nat.toUInt32, UInt32.toNat_ofNat', UInt8.toNat_toUInt32,Nat.mod_eq_of_lt
        (by have := r.dm; omega)]
    rw [Match.backCode,eq]; exact eqd
  have hs : r.start+15 ≤ c := by unfold Match.start; have := r.lengths; have := r.ln; omega
  have he : ds = b >>> r.start.toUInt64 := by
    unfold ds back
    rw [hpk,shift_cast (r.split_fields b).2.2.1]
  refine ⟨r,⟨picks_resolve _ _ b c (by omega) D.v.first hn,?_,by have := r.bounds b; omega,hs⟩,
    hpk,hde⟩
  rw [← he]
  exact picks_resolve _ _ ds _ (by omega) D.v.second hm

def Smaller (n : Nat) : Prop :=
  ∀ (pos cnt : USize) (bits : UInt64) (a : ByteArray) (p : USize) (k av : Nat),
    WideBufCorr D.data k pos.toNat bits cnt.toNat av → a.size < USize.size →
    p.toNat ≤ a.size → a.size - p.toNat < n →
    observe (D.run pos bits cnt a p) = observe (D.ref pos.toNat bits cnt.toNat a p)

theorem slow_literal {pos cnt : USize} {b : UInt64} {k av : Nat} {a : ByteArray} {p : USize}
    (h : WideBufCorr D.data k pos.toNat b cnt.toNat av) (ha : a.size < USize.size)
    (room : p.toNat+299 ≤ a.size) (hc : 48 ≤ cnt.toNat)
    (ih : D.Smaller (a.size-p.toNat)) (le : UInt32) (eq : le = resolve D.lit D.ld b)
    (nz : (unpackLen le).toUSize ≠ 0) (hx : unpackSym le < 256) :
    observe (D.resumeWith D.table D.size a.size pos (b >>> (unpackLen le).toUSize.toUInt64)
      (cnt-(unpackLen le).toUSize) (a.uset p (unpackSym le).toUInt8 (by omega)) (p+1)) =
      observe (D.ref pos.toNat b cnt.toNat a p) := by
  have hn : 0 < (unpackLen le).toNat := Nat.pos_of_ne_zero (fun he =>
    nz (USize.toNat_inj.mp (by rw [UInt8.toNat_toUSize,he,USize.toNat_zero])))
  have hb : (unpackLen le).toNat ≤ 15 := by rw [eq]; exact resolve_bound _ _ D.v.first _
  have first : Picks D.lit D.ld b cnt.toNat (unpackSym le) (unpackLen le).toNat := by
    rw [eq] at hn ⊢
    exact picks_resolve _ _ _ _ (by omega) D.v.first hn
  have hp : (p+1).toNat = p.toNat+1 := by
    rw [USize.toNat_add,USize.toNat_one,Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; omega)]
  rw [D.ref_literal h (by omega) first hx hn a p (by omega), ByteArray.uset_eq_set!,
      shift_cast (UInt8.toNat_toUSize _)]
  let out := a.set! p.toNat (unpackSym le).toUInt8
  have sz : out.size = a.size := ByteArray.size_set! ..
  have corr := h.consume (by omega : (unpackLen le).toNat ≤ cnt.toNat) (by omega)
  have sub : (cnt-(unpackLen le).toUSize).toNat = cnt.toNat-(unpackLen le).toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [UInt8.toNat_toUSize]; omega)),
      UInt8.toNat_toUSize]
  rw [← sub] at corr ⊢
  have res := ih pos (cnt-(unpackLen le).toUSize) _ out (p+1) _ _ corr
    (by omega) (by omega) (by omega)
  unfold run at res
  rw [sz] at res
  exact res

theorem slow_match {pos cnt : USize} {b : UInt64} {k av : Nat} {a : ByteArray} {p : USize}
    (h : WideBufCorr D.data k pos.toNat b cnt.toNat av) (ha : a.size < USize.size)
    (room : p.toNat+299 ≤ a.size) (hc : 48 ≤ cnt.toNat)
    (ih : D.Smaller (a.size-p.toNat))
    (pk de : UInt32) (ep : pk = mainPack (resolve D.lit D.ld b))
    (ed : de = backPack (resolve D.dist D.dd (back b pk)))
    (hp : pk ≠ 0) (hd : de ≠ 0) :
    let ds := back b pk
    let d := value de ds
    let l := value pk b
    observe (if d > p then .error "Inflate: distance exceeds cursor"
      else D.resumeWith D.table D.size a.size pos (back ds de) (cnt-cost pk-cost de)
        (copyRun a p d l room) (p+l)) =
      observe (D.ref pos.toNat b cnt.toNat a p) := by
  obtain ⟨r,reads,rfl,rfl⟩ := D.split_reads _ _ hc pk de ep ed hp hd
  have hs := (r.split_fields b).2.2.1
  have ht := (r.back_fields b).2.2.1
  have he := (r.split_fields b).2.2.2
  have hw := (r.back_fields b).2.2.2
  have hb := r.bounds b
  have hu : r.start+(r.m+r.y) = r.used := rfl
  have sub : (cnt-cost r.splitCode-cost r.backCode).toNat = cnt.toNat-r.used := by
    have hj : (cnt-cost r.splitCode).toNat = cnt.toNat-r.start := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)),hs]
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)),hj,ht,Nat.sub_sub,hu]
  have bit : back (back b r.splitCode) r.backCode = b >>> r.used.toUInt64 := by
    rw [back,back,shift_cast hs,shift_cast ht,pair_shift _ (by omega),hu]
  have dist : (value r.backCode (back b r.splitCode)).toNat = r.dist b := by
    rwa [back,shift_cast hs]
  have action := D.split_effect h reads ha room _ _ dist he
  dsimp only
  rw [bit]
  unfold splitOut at action
  split
  · rename_i hit
    rw [ite_eq_left hit] at action
    rcases action with ⟨_,_,e,_⟩|⟨_,eq⟩
    · cases e
    · exact eq.symm
  · rename_i hit
    rw [ite_eq_right hit] at action
    rcases action with ⟨o,q,ok,sz,gt,le,_,_,corr,eq⟩|⟨⟨_,e⟩,_⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
      rw [← sub] at corr eq
      have res := ih pos (cnt-cost r.splitCode-cost r.backCode) _ _ _ _ _ corr
        (by omega) le (by omega)
      unfold run at res
      rw [sz] at res
      exact res.trans eq.symm
    · cases e

theorem slow_ok {pos cnt : USize} {b : UInt64} {k av : Nat} {a : ByteArray} {p : USize}
    (h : WideBufCorr D.data k pos.toNat b cnt.toNat av) (ha : a.size < USize.size)
    (room : p.toNat+299 ≤ a.size) (hc : 48 ≤ cnt.toNat)
    (ih : D.Smaller (a.size-p.toNat)) :
    observe (D.slow D.table D.size pos b cnt a p room) =
    observe (D.ref pos.toNat b cnt.toNat a p) := by
  unfold slow
  dsimp only
  split
  · split
    · rename_i hit
      exact D.slow_literal h ha room hc ih _ rfl hit.1 hit.2
    · rw [D.kim_ref h]
  · rename_i hp
    split
    · rw [D.kim_ref h]
    · rename_i hd
      exact D.slow_match h ha room hc ih _ _ rfl rfl hp hd

end Zip.Native.Pipeline.Decoder

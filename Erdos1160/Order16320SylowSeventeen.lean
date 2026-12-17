module

public import Erdos1160.Order16320OctetColumns
public import Erdos1160.SeedThirteenFullSimpleRows
public import Erdos1160.ConjugacyActionIncidence
import all Erdos1160.CyclicSylowInverseFusion
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order3960RadicalQuotients
import Erdos1160.Order1680SimpleNormalizers
import Erdos1160.EvenInvolutionFixedPoints
import Erdos1160.SylowCore
import Mathlib.Data.Sum.Basic

/-!
# Sylow seventeen subgroups at order 16320
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

local instance order16320PrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem order16320_sylow_seventeen (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 16320) (hn : ¬ Group.IsSolvable G) (P : Sylow 17 G) :
    Nat.card P = 17 ∧ Nat.card (Sylow 17 G) = 120 ∧ Nat.card (normalizer (P : Set G)) = 136 := by
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 960) hG (by decide)
  have ht : ∀ d ∈ (960 : ℕ).divisors, d ≡ 1 [MOD 17] → d = 1 ∨ d = 120 := by decide +kernel
  have hc := (ht _ (Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, by decide⟩)
    (card_sylow_modEq_one 17 G)).resolve_left (false_of_unique_prime_sylow hn P hP)
  have hh := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hc, hG] at hh
  exact ⟨hP, hc, by omega⟩

/-- Every proper subgroup containing a Sylow seventeen subgroup normalizes it. -/
theorem order16320_le_normalizer_of_proper (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 16320) (P : Sylow 17 G) (hP : Nat.card P = 17)
    (H : Subgroup G) (hne : H ≠ ⊤) (hPH : P.toSubgroup ≤ H) : H ≤ normalizer (P : Set G) := by
  let Q := P.subtype hPH
  have hQ : Nat.card Q = 17 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hi := Q.toSubgroup.card_mul_index
  have htot := H.card_mul_index
  rw [hQ] at hi
  rw [← hi, hG, mul_assoc] at htot
  have hmul : Q.index * H.index = 960 := by omega
  have hd := Q.card_dvd_index.trans (show Q.index ∣ 960 from ⟨H.index, hmul.symm⟩)
  have ht : ∀ d ∈ (960 : ℕ).divisors, d ≡ 1 [MOD 17] → d = 1 ∨ d = 120 := by decide +kernel
  rcases ht _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 17 H) with h | h
  · let : Subsingleton (Sylow 17 H) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hPH).mp Q.normal_of_subsingleton
  · have h120 : 120 ∣ Q.index := h ▸ Q.card_dvd_index
    have hle : 120 ≤ Q.index := Nat.le_of_dvd (Nat.pos_of_ne_zero Q.toSubgroup.index_ne_zero_of_finite) h120
    have hs := Nat.mul_le_mul_right H.index hle
    rw [hmul] at hs
    have hcore : H.normalCore = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
        (fun he => hne (top_le_iff.mp (he ▸ H.normalCore_le)))
    let f := MulAction.toPermHom G (G ⧸ H)
    have hf : Function.Injective f :=
      (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hcore)
    have hfac := card_dvd_of_injective f hf
    rw [hG, Nat.card_perm, ← H.index_eq_card] at hfac
    exact ((by decide : ¬ 16320 ∣ Nat.factorial 8) (hfac.trans (Nat.factorial_dvd_factorial (by omega)))).elim

private theorem power_mul_seventeen {G : Type*} [Group G] (x : G) (hx : orderOf x = 17)
    (k a : ZMod 17) : x ^ (k * a).val = (x ^ k.val) ^ a.val := by
  rw [← pow_mul]
  apply pow_eq_pow_iff_modEq.mpr
  rw [hx]
  apply (ZMod.natCast_eq_natCast_iff _ _ 17).mp
  simp

/-- A self-centralizing Sylow seventeen subgroup gives exactly the eight square multipliers. -/
theorem false_of_order16320_self_centralizing (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 16320) (hn : ¬ Group.IsSolvable G) (P : Sylow 17 G)
    (hC : Nat.card (centralizer (P : Set G)) = 17) : False := by
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨hP, _, hN⟩ := order16320_sylow_seventeen G hG hn P
  let f := P.toSubgroup.normalizerMonoidHom
  obtain ⟨hprod, _, _⟩ := order1680_prime_sylow_centralizer_arithmetic hn P hP
  change Nat.card (centralizer (P : Set G)) * Nat.card f.range = _ at hprod
  rw [hC, hN] at hprod
  have height : Nat.card f.range = 8 := by omega
  obtain ⟨xP, hxP⟩ := exists_prime_orderOf_dvd_card' (G := P) 17 (by rw [hP])
  let x : G := xP
  have hx : orderOf x = 17 := (Subgroup.orderOf_coe xP).trans hxP
  let e (a : ZMod 17) : P := xP ^ a.val
  have he : Function.Bijective e := (Nat.bijective_iff_injective_and_card e).mpr
    ⟨power_injective xP hxP, (Nat.card_zmod 17).trans hP.symm⟩
  choose k hk using fun v : f.range => he.surjective (v.val xP)
  have hact (v : f.range) (a : ZMod 17) : v.val (e a) = e (k v * a) := by
    change v.val (xP ^ a.val) = xP ^ (k v * a).val
    rw [map_pow, ← hk v, power_mul_seventeen xP hxP]
  have hp8 (v : f.range) : (k v)^8 = 1 := by
    have hp : v.val ^ 8 = 1 := by
      have hh := pow_card_eq_one' (x := v)
      rw [height] at hh
      exact congrArg Subtype.val hh
    have h := congrArg (fun u : MulAut P => u (e 1)) hp
    change (v.val ^ 8) (e 1) = (1 : MulAut P) (e 1) at h
    simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply] at h
    rw [hact, hact, hact, hact, hact, hact, hact, hact] at h
    simpa [pow_succ, mul_assoc] using he.injective h
  let U := {s : ZMod 17 // s^8 = 1}
  let lift (v : f.range) : U := ⟨k v, hp8 v⟩
  have hcard : Nat.card U = 8 := by
    change Nat.card {s : ZMod 17 // s^8 = 1} = 8
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hlift : Function.Bijective lift := by
    apply (Nat.bijective_iff_injective_and_card lift).mpr
    refine ⟨?_, height.trans hcard.symm⟩
    intro v w heq
    have hk' : k v = k w := congrArg Subtype.val heq
    apply Subtype.ext
    apply MulEquiv.ext
    intro y
    obtain ⟨a, rfl⟩ := he.surjective y
    rw [hact, hact, hk']
  have hspan (a : ZMod 17) (ha : a ≠ 0) := power_generates P.toSubgroup hP x xP.property hx a ha
  have hcases : ∀ s : ZMod 17, s^8 = 1 ↔ ∃ i, s = mult16320 i := by decide +kernel
  apply false_of_order16320_octet_fusion hG x hx
  · intro a ha
    have heq : centralizer ({x ^ a.val} : Set G) = centralizer (P.toSubgroup : Set G) := by
      rw [← hspan a ha, zpowers_eq_closure, centralizer_closure]
    rwa [heq]
  intro a b ha hb
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    have hh : MulAut.conj g (x ^ a.val) = x ^ b.val := hg
    have hgn : g ∈ normalizer (P : Set G) := by
      apply mem_normalizer_iff_map_conj_eq.mpr
      calc
        P.toSubgroup.map (MulAut.conj g).toMonoidHom =
            (zpowers (x ^ a.val)).map (MulAut.conj g).toMonoidHom :=
          congrArg (fun H : Subgroup G => H.map (MulAut.conj g).toMonoidHom) (hspan a ha).symm
        _ = zpowers (x ^ b.val) := by rw [MonoidHom.map_zpowers]; exact congrArg zpowers hh
        _ = P.toSubgroup := hspan b hb
    let n : normalizer (P : Set G) := ⟨g, hgn⟩
    let v := f.rangeRestrict n
    have hm : MulAut.conj g (x ^ a.val) = x ^ (k v * a).val := congrArg Subtype.val (hact v a)
    have heq := (power_injective x hx) (hh.symm.trans hm)
    obtain ⟨i, hi⟩ := (hcases _).mp (hp8 v)
    exact ⟨i, by simpa only [hi] using heq⟩
  · intro h
    have hmove (s : ZMod 17) (hs : s^8 = 1) : IsConj (x ^ a.val) (x ^ (s*a).val) := by
      obtain ⟨v, hv⟩ := hlift.surjective (⟨s, hs⟩ : U)
      obtain ⟨n, hn'⟩ := v.property
      have hk' : k v = s := congrArg Subtype.val hv
      have hh := hact v a
      rw [← hn', hk'] at hh
      exact isConj_iff.mpr ⟨n.val, congrArg Subtype.val hh⟩
    obtain ⟨i, rfl⟩ := h
    exact hmove _ ((hcases _).mpr ⟨i, rfl⟩)

end Erdos1160

/-- info: 'Erdos1160.false_of_order16320_self_centralizing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.false_of_order16320_self_centralizing

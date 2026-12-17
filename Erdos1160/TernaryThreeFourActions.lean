module

public import Erdos1160.TernarySylowTwoMatrices
import all Erdos1160.TernarySylowTwoBlocks
import all Erdos1160.TernarySylowTwoMatrices
import all Erdos1160.OrderOneHundredEightActions
import Erdos1160.KleinFourBasisChanges
import Erdos1160.TernaryThreeFourCode
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Tactic.FinCases

/-!
# Order-four actions into a ternary Sylow subgroup

The Sylow two subgroup in dimension three is the product of the dimension-two
model and the two scalar units. The finite charts cover the possible images
of generators for the two groups of order four.
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

set_option autoImplicit false

private abbrev CyclicFour := Multiplicative (ZMod 4)
private abbrev KleinFour := Multiplicative (ZMod 2 × ZMod 2)
private abbrev TernaryThreeTarget := ternaryThreeSubgroup ternaryTwoSubgroup

private def signUnit (b : Bool) : (ZMod 3)ˣ := if b then -1 else 1

private theorem neg_one_unit_ne_one : (-1 : (ZMod 3)ˣ) ≠ 1 := by
  intro h
  exact (by decide : (-1 : ZMod 3) ≠ 1) (congrArg Units.val h)

private theorem signUnit_mul (b c : Bool) :
    signUnit (xor b c) = signUnit b * signUnit c := by
  cases b <;> cases c <;> simp [signUnit]

private noncomputable def signEquiv : Bool ≃ (ZMod 3)ˣ := by
  refine Equiv.ofBijective signUnit ⟨?_, ?_⟩
  · intro b c h
    cases b <;> cases c
    · rfl
    · exact (neg_one_unit_ne_one h.symm).elim
    · exact (neg_one_unit_ne_one h).elim
    · rfl
  · intro u
    by_cases hu : u = 1
    · exact ⟨false, hu.symm⟩
    · obtain ⟨v, _, hv⟩ := (Nat.card_eq_two_iff' (1 : (ZMod 3)ˣ)).mp card_ternaryUnits
      exact ⟨true, (hv (-1) neg_one_unit_ne_one).trans (hv u hu).symm⟩

private noncomputable def decode : TernaryThreeFourCode ≃ TernaryThreeTarget :=
  (Equiv.prodCongr codeEquiv signEquiv).trans (threeEquiv ternaryTwoSubgroup).toEquiv

private theorem decode_one : decode ternaryThreeFourOne = 1 := by
  change threeEquiv ternaryTwoSubgroup (codeEquiv (0, false), 1) = 1
  rw [← map_one (threeEquiv ternaryTwoSubgroup)]
  apply congrArg (threeEquiv ternaryTwoSubgroup)
  exact Prod.ext (Subtype.ext (Units.ext coe_code_zero)) rfl

private theorem decode_mul (p q : TernaryThreeFourCode) :
    decode (ternaryThreeFourMul p q) = decode p * decode q := by
  change threeEquiv ternaryTwoSubgroup (codeEquiv (codeMul p.1 q.1), signUnit (xor p.2 q.2)) =
    threeEquiv ternaryTwoSubgroup (codeEquiv p.1, signUnit p.2) *
      threeEquiv ternaryTwoSubgroup (codeEquiv q.1, signUnit q.2)
  rw [← map_mul]
  apply congrArg (threeEquiv ternaryTwoSubgroup)
  exact Prod.ext (Subtype.ext (codeUnit_mul _ _).symm) (signUnit_mul _ _)

private theorem decode_inv (p : TernaryThreeFourCode) :
    decode (ternaryThreeFourInv p) = (decode p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← decode_mul, ← decode_one]
  apply congrArg decode
  revert p
  decide +kernel

private theorem decode_conj (s p : TernaryThreeFourCode) :
    decode (ternaryThreeFourConj s p) = MulAut.conj (decode s) (decode p) := by
  simp only [ternaryThreeFourConj, decode_mul, decode_inv, MulAut.conj_apply]

private def cyclicImageHom {G : Type*} [Group G] (n : ℕ) [NeZero n] (a : G) (ha : a ^ n = 1) :
    Multiplicative (ZMod n) →* G where
  toFun i := a ^ i.toAdd.val
  map_one' := by change a ^ (0 : ZMod n).val = 1; rw [ZMod.val_zero, pow_zero]
  map_mul' i j := by
    change a ^ (i.toAdd + j.toAdd).val = a ^ i.toAdd.val * a ^ j.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ ha).symm

private theorem cyclicImageHom_one {G : Type*} [Group G] (n : ℕ) [NeZero n] [Fact (1 < n)]
    (a : G) (ha : a ^ n = 1) : cyclicImageHom n a ha (Multiplicative.ofAdd 1) = a := by
  change a ^ (1 : ZMod n).val = a
  rw [ZMod.val_one, pow_one]

private theorem cyclic_rep_fourth_power (i : Fin 10) :
    decode (ternaryThreeCyclicRepresentative i) ^ 4 = 1 := by
  have h := congrArg decode (ternaryThreeCyclicRepresentative_valid i)
  rw [decode_one, decode_mul, decode_mul, ← pow_two, ← pow_two, ← pow_mul] at h
  exact h

private noncomputable def cyclicRep (i : Fin 10) : CyclicFour →* TernaryThreeTarget :=
  cyclicImageHom 4 (decode (ternaryThreeCyclicRepresentative i)) (cyclic_rep_fourth_power i)

private theorem cyclic_rep_generator (i : Fin 10) :
    cyclicRep i cyclicFourGenerator = decode (ternaryThreeCyclicRepresentative i) := by
  let : Fact (1 < 4) := ⟨by decide⟩
  exact cyclicImageHom_one 4 _ _

private theorem cyclic_four_action_cover (φ : CyclicFour →* TernaryThreeTarget) :
    ∃ (i : Fin 10) (s : TernaryThreeTarget), φ = (MulAut.conj s).toMonoidHom.comp (cyclicRep i) := by
  let p := decode.symm (φ cyclicFourGenerator)
  have hp : decode p = φ cyclicFourGenerator := decode.apply_symm_apply _
  have hgen : cyclicFourGenerator ^ 4 = 1 := by decide +kernel
  have h4 : ternaryThreeFourMul (ternaryThreeFourMul p p) (ternaryThreeFourMul p p) =
      ternaryThreeFourOne := by
    apply decode.injective
    rw [decode_mul, decode_mul, hp, decode_one, ← pow_two, ← pow_two, ← pow_mul, ← map_pow]
    exact congrArg (fun x => φ x) hgen |>.trans (map_one _)
  obtain ⟨i, s, hs⟩ := ternaryThreeCyclicCoverage p h4
  refine ⟨i, decode s, MonoidHom.ext fun g => ?_⟩
  obtain ⟨j, rfl⟩ := cyclicFourGenerator_cover g
  rw [map_pow, map_pow]
  have h := congrArg decode hs
  rw [decode_conj, hp] at h
  change φ cyclicFourGenerator ^ j.val =
    MulAut.conj (decode s) (cyclicRep i cyclicFourGenerator) ^ j.val
  rw [cyclic_rep_generator, h]

private def kleinFactors : KleinFour →* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) where
  toFun z := (Multiplicative.ofAdd z.toAdd.1, Multiplicative.ofAdd z.toAdd.2)
  map_one' := rfl
  map_mul' _ _ := rfl

private def kleinImageHom {G : Type*} [Group G] (a b : G) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hab : Commute a b) : KleinFour →* G :=
  ((cyclicImageHom 2 a ha).noncommCoprod (cyclicImageHom 2 b hb)
    (fun i j => hab.pow_pow i.toAdd.val j.toAdd.val)).comp kleinFactors

private theorem kleinRep_valid (r : Fin 11) :
    let p := decode (ternaryThreeKleinRepresentative r).1
    let q := decode (ternaryThreeKleinRepresentative r).2
    p ^ 2 = 1 ∧ q ^ 2 = 1 ∧ Commute p q := by
  obtain ⟨hp, hq, hcomm⟩ := ternaryThreeKleinRepresentative_valid r
  refine ⟨?_, ?_, ?_⟩
  · simpa only [decode_mul, decode_one, pow_two] using congrArg decode hp
  · simpa only [decode_mul, decode_one, pow_two] using congrArg decode hq
  · change _ * _ = _ * _
    simpa only [decode_mul] using congrArg decode hcomm

private noncomputable def kleinRep (r : Fin 11) : KleinFour →* TernaryThreeTarget :=
  kleinImageHom _ _ (kleinRep_valid r).1 (kleinRep_valid r).2.1 (kleinRep_valid r).2.2

private theorem klein_rep_generator (r : Fin 11) (i : Fin 3) :
    kleinRep r (kleinFourNonidentity i) = decode (ternaryThreeKleinGenerator r i) := by
  let p := (ternaryThreeKleinRepresentative r).1
  let q := (ternaryThreeKleinRepresentative r).2
  fin_cases i
  · change decode p ^ (1 : ℕ) * decode q ^ (0 : ℕ) = decode p
    rw [pow_one, pow_zero, mul_one]
  · change decode p ^ (0 : ℕ) * decode q ^ (1 : ℕ) = decode q
    rw [pow_zero, pow_one, one_mul]
  · change decode p ^ (1 : ℕ) * decode q ^ (1 : ℕ) = decode (ternaryThreeFourMul p q)
    rw [pow_one, pow_one, decode_mul]

private theorem klein_four_action_cover (φ : KleinFour →* TernaryThreeTarget) :
    ∃ (i : Fin 11) (s : TernaryThreeTarget) (e : MulAut KleinFour),
      φ = (MulAut.conj s).toMonoidHom.comp ((kleinRep i).comp e.toMonoidHom) := by
  let p := decode.symm (φ kleinFourFirst)
  let q := decode.symm (φ kleinFourSecond)
  have hp : decode p = φ kleinFourFirst := decode.apply_symm_apply _
  have hq : decode q = φ kleinFourSecond := decode.apply_symm_apply _
  have hp2 : ternaryThreeFourMul p p = ternaryThreeFourOne := by
    apply decode.injective
    rw [decode_mul, hp, decode_one, ← pow_two, ← map_pow, klein_four_first_sq, map_one]
  have hq2 : ternaryThreeFourMul q q = ternaryThreeFourOne := by
    apply decode.injective
    rw [decode_mul, hq, decode_one, ← pow_two, ← map_pow, klein_four_second_sq, map_one]
  have hcomm : ternaryThreeFourMul p q = ternaryThreeFourMul q p := by
    apply decode.injective
    rw [decode_mul, decode_mul, hp, hq, ← map_mul, ← map_mul, mul_comm]
  obtain ⟨r, s, i, j, hij, hi, hj⟩ := ternaryThreeKleinCoverage p q hp2 hq2 hcomm
  let e := kleinFourBasisChange i j hij
  have hfirst : φ kleinFourFirst = MulAut.conj (decode s) (kleinRep r (e kleinFourFirst)) := by
    have h := congrArg decode hi
    rw [decode_conj, hp] at h
    change φ kleinFourFirst = MulAut.conj (decode s)
      (kleinRep r (kleinFourBasisChange i j hij (Multiplicative.ofAdd (1, 0))))
    rw [kleinFourBasisChange_apply_x, klein_rep_generator]
    exact h.symm
  have hsecond : φ kleinFourSecond = MulAut.conj (decode s) (kleinRep r (e kleinFourSecond)) := by
    have h := congrArg decode hj
    rw [decode_conj, hq] at h
    change φ kleinFourSecond = MulAut.conj (decode s)
      (kleinRep r (kleinFourBasisChange i j hij (Multiplicative.ofAdd (0, 1))))
    rw [kleinFourBasisChange_apply_y, klein_rep_generator]
    exact h.symm
  refine ⟨r, decode s, e, MonoidHom.ext fun x => ?_⟩
  let ψ := (MulAut.conj (decode s)).toMonoidHom.comp ((kleinRep r).comp e.toMonoidHom)
  change φ x = ψ x
  rcases klein_four_cover x with rfl | rfl | rfl | rfl
  · rw [map_one, map_one]
  · exact hfirst
  · exact hsecond
  · rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) hfirst hsecond

local instance ternaryThreeFourActionsPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem ternaryThreeTarget_index : TernaryThreeTarget.index = 351 := by
  have hp := (ternaryThreeSubgroup ternaryTwoSubgroup).card_mul_index
  have hTarget : Nat.card TernaryThreeTarget = 32 :=
    card_ternaryThreeSubgroup _ card_ternaryTwoSubgroup
  have hL : Nat.card (GL (Fin 3) (ZMod 3)) = 11232 :=
    (Matrix.card_GL_field (𝔽 := ZMod 3) 3).trans (by decide +kernel)
  change Nat.card TernaryThreeTarget * TernaryThreeTarget.index = _ at hp
  rw [hTarget, hL] at hp
  omega

private def ternaryThreeSylow : Sylow 2 (GL (Fin 3) (ZMod 3)) :=
  (IsPGroup.of_card (n := 5) (card_ternaryThreeSubgroup _ card_ternaryTwoSubgroup)).toSylow
    (by rw [ternaryThreeTarget_index]; decide)

/-- The two groups of order four have charts of sizes ten and eleven in a
common Sylow two subgroup of the ternary automorphism group. -/
theorem exists_ternary_three_sylow_four_action_reps :
    ∃ T : Sylow 2 (GL (Fin 3) (ZMod 3)),
      (∃ a : Fin 10 → (Multiplicative (ZMod 4) →* T), ∀ φ, ∃ (i : Fin 10) (s : T),
        φ = (MulAut.conj s).toMonoidHom.comp (a i)) ∧
      (∃ b : Fin 11 → (Multiplicative (ZMod 2 × ZMod 2) →* T), ∀ φ, ∃ (i : Fin 11) (s : T) (e : MulAut (Multiplicative (ZMod 2 × ZMod 2))),
        φ = (MulAut.conj s).toMonoidHom.comp ((b i).comp e.toMonoidHom)) := by
  exact ⟨ternaryThreeSylow, ⟨cyclicRep, cyclic_four_action_cover⟩, ⟨kleinRep, klein_four_action_cover⟩⟩

/--
info: 'Erdos1160.exists_ternary_three_sylow_four_action_reps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_ternary_three_sylow_four_action_reps

end Erdos1160

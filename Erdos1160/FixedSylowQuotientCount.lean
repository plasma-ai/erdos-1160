module

public import Erdos1160.FixedSylowExtensionFiber

import all Erdos1160.RelativeSylowExtensionCover
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.SylowCore

/-!
# Counts with a fixed Sylow two group and quotient

The quotient map on the Sylow two group determines a marked kernel and
restriction. Counting the maps and their extension fibers bounds the family.
-/

@[expose] public section

namespace Erdos1160

private def extensionByKernel {E Q : Type} [Group E] [Group Q] (f : E →* Q)
    (hf : Function.Surjective f) : GroupExtension f.ker E Q where
  inl := f.ker.subtype
  rightHom := f
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := Subgroup.range_subtype _
  rightHom_surjective := hf

private theorem gWith_le_of_fixed_sylow_two_and_quotient_of_marked_fibers
    (A Q : Type) [Group A] [Finite A] [Group Q] [Finite Q]
    {a u q : ℕ} (hA : Nat.card A = 2 ^ a) (hQ : Nat.card Q = 2 ^ u * q)
    (hq : Odd q) (hu : u ≤ a) {B : ℕ}
    (hB : ∀ (N : FiniteGrp.{0}), Nat.card N = 2 ^ (a - u) →
      ∀ (P : Sylow 2 Q) {E₀ : Type} [Group E₀] (R : GroupExtension N E₀ P),
        gWith (fun E => ∃ S : GroupExtension N E Q, Nonempty ((S.restrict P).Equiv R))
          (Nat.card N * Nat.card Q) ≤ B) :
    gWith (fun E => ∃ g : E →* Q, Function.Surjective g ∧
      ∃ T : Sylow 2 E, Nonempty (A ≃* T)) (2 ^ a * q) ≤ 2 ^ (a * u) * B := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Q := default
  let I := {f : A →* P // Function.Surjective f}
  let : Finite (A →* P) :=
    Finite.of_injective (fun f : A →* P => (f : A → P)) DFunLike.coe_injective
  let : Fintype I := Fintype.ofFinite I
  let C (i : I) (E : FiniteGrp.{0}) := ∃ S : GroupExtension i.val.ker E Q,
    Nonempty ((S.restrict (P : Subgroup Q)).Equiv (extensionByKernel i.val i.property))
  have hP : Nat.card P = 2 ^ u :=
    (sylow_card_index_of_card_eq_prime_pow_mul P hQ hq.not_two_dvd_nat).1
  have hpow : 2 ^ (a - u) * 2 ^ u = 2 ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hu]
  have horder : 2 ^ (a - u) * Nat.card Q = 2 ^ a * q := by
    rw [hQ, ← mul_assoc, hpow]
  have hcount (i : I) : gWith (C i) (2 ^ a * q) ≤ B := by
    have hker : Nat.card i.val.ker = 2 ^ (a - u) := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < (2 : ℕ) ^ u by positivity)
      have h := Subgroup.card_ker_mul_card_of_surjective i.property
      rw [hA, hP] at h
      exact h.trans hpow.symm
    have h := hB (FiniteGrp.of i.val.ker) hker P (extensionByKernel i.val i.property)
    rw [show Nat.card (FiniteGrp.of i.val.ker) = 2 ^ (a - u) from hker, horder] at h
    exact h
  have hI : Nat.card I ≤ 2 ^ (a * u) := calc
    _ ≤ Nat.card (A →* P) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ Nat.card P ^ Group.rank A := card_monoidHom_le_card_pow_rank
    _ ≤ (2 ^ u) ^ a := by
      rw [hP]
      exact Nat.pow_le_pow_right (by positivity) (rank_le_of_card_two_pow A hA)
    _ = _ := by rw [← pow_mul, mul_comm u a]
  calc
    _ ≤ ∑ i : I, gWith (C i) (2 ^ a * q) := by
      apply Higman.gWith_le_sum_of_order_cover C
      rintro E hE ⟨g, hg, T, ⟨i⟩⟩
      have hker : Nat.card g.ker = 2 ^ (a - u) :=
        Nat.eq_of_mul_eq_mul_right Nat.card_pos
          ((Subgroup.card_ker_mul_card_of_surjective hg).trans (hE.trans horder.symm))
      let U := P.comapOfKerIsPGroup g (IsPGroup.of_card hker) (by
        rw [g.range_eq_top_of_surjective hg]
        exact le_top)
      let e : A ≃* (P : Subgroup Q).comap g := i.trans (T.equiv U)
      let p := quotientOnPreimage g (P : Subgroup Q)
      let f := p.comp e.toMonoidHom
      have hf : Function.Surjective f := (quotientOnPreimage_surjective hg _).comp e.surjective
      let k : f.ker ≃* g.ker := (RelativeSylowExtension.changeLeftKer (f := p) e).trans
        (quotientOnPreimageKerEquiv g (P : Subgroup Q))
      let S := changeKernel k (extensionByKernel g hg)
      let eR : (extensionByKernel f hf).Equiv (S.restrict (P : Subgroup Q)) :=
        { __ := e
          inl_comm := by
            funext x
            apply Subtype.ext
            rfl
          rightHom_comm := rfl }
      exact ⟨⟨f, hf⟩, S, ⟨eR.symm⟩⟩
    _ ≤ ∑ _ : I, B := Finset.sum_le_sum fun i _ => hcount i
    _ = Nat.card I * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hI

/-- With a fixed Sylow two group and quotient of the same odd part, count the
possible quotient maps on the Sylow two group and the extensions over them. -/
theorem gWith_le_of_fixed_sylow_two_and_quotient
    (A Q : Type) [Group A] [Finite A] [Group Q] [Finite Q]
    {a u q : ℕ} (hA : Nat.card A = 2 ^ a) (hQ : Nat.card Q = 2 ^ u * q)
    (hq : Odd q) (hu : u ≤ a) :
    gWith (fun E => ∃ g : E →* Q, Function.Surjective g ∧
      ∃ T : Sylow 2 E, Nonempty (A ≃* T)) (2 ^ a * q) ≤
      2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length
  have hodd : oddPart (Nat.card Q) = q := by
    rw [hQ, oddPart, Nat.ordCompl_pow_mul_of_not_dvd u Nat.prime_two hq.not_two_dvd_nat]
  refine (gWith_le_of_fixed_sylow_two_and_quotient_of_marked_fibers
    A Q hA hQ hq hu (B := 2 ^ b) ?_).trans_eq ?_
  · intro N hN P E₀ _ R
    have h := gWith_extension_le_pow_of_fixed_sylow_two_restrict N Q hN P R
    rwa [hodd] at h
  · rw [← pow_add, add_assoc]

/-- When the quotient has a solvable odd Hall subgroup, a single
conjugator suffices to record the action left after fixing the Sylow map. -/
theorem gWith_le_of_fixed_sylow_two_and_solvable_hall_quotient
    (A Q : Type) [Group A] [Finite A] [Group Q] [Finite Q]
    {a u q : ℕ} (hA : Nat.card A = 2 ^ a) (hQ : Nat.card Q = 2 ^ u * q)
    (hq : Odd q) (hu : u ≤ a) (H : Subgroup Q) [Group.IsSolvable H] (hH : Nat.card H = q) :
    gWith (fun E => ∃ g : E →* Q, Function.Surjective g ∧
      ∃ T : Sylow 2 E, Nonempty (A ≃* T)) (2 ^ a * q) ≤
      2 ^ (a * u + (a - u) ^ 2) * q ^ (2 * (a - u)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (gWith_le_of_fixed_sylow_two_and_quotient_of_marked_fibers
    A Q hA hQ hq hu (B := 2 ^ ((a - u) ^ 2) * q ^ (2 * (a - u))) ?_).trans_eq ?_
  · intro N hN P E₀ _ R
    exact gWith_extension_le_of_fixed_sylow_two_restrict_of_solvable_hall
      N Q hN hQ hq H hH P R
  · rw [← mul_assoc, ← pow_add]

/-- A normal solvable odd Hall subgroup of a fixed quotient supplies a
solvable Hall subgroup for the count with a prescribed Sylow two group. -/
theorem gWith_le_of_fixed_sylow_two_and_normal_solvable_hall_quotient
    (A Q : Type) [Group A] [Finite A] [Group Q] [Finite Q]
    {a u q : ℕ} (hA : Nat.card A = 2 ^ a) (hQ : Nat.card Q = 2 ^ u * q)
    (hq : Odd q) (hu : u ≤ a) (hHall : HasNormalSolvable q (FiniteGrp.of Q)) :
    gWith (fun E => ∃ g : E →* Q, Function.Surjective g ∧
      ∃ T : Sylow 2 E, Nonempty (A ≃* T)) (2 ^ a * q) ≤
      2 ^ (a * u + (a - u) ^ 2) * q ^ (2 * (a - u)) := by
  change ∃ H : Subgroup Q, H.Normal ∧ Group.IsSolvable H ∧ Nat.card H = q at hHall
  obtain ⟨H, _, hHS, hH⟩ := hHall
  let : Group.IsSolvable H := hHS
  exact gWith_le_of_fixed_sylow_two_and_solvable_hall_quotient A Q hA hQ hq hu H hH

end Erdos1160

/-- info: 'Erdos1160.gWith_le_of_fixed_sylow_two_and_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_le_of_fixed_sylow_two_and_quotient

/-- info: 'Erdos1160.gWith_le_of_fixed_sylow_two_and_solvable_hall_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_le_of_fixed_sylow_two_and_solvable_hall_quotient

/-- info: 'Erdos1160.gWith_le_of_fixed_sylow_two_and_normal_solvable_hall_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_le_of_fixed_sylow_two_and_normal_solvable_hall_quotient

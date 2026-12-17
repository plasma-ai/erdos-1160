module

public import Erdos1160.BinaryOddSylowAut
public import Erdos1160.MarkedExtensionOuterAction
public import Erdos1160.NormalSolvableHall
public import Erdos1160.OddSylowRestrictionCount

import all Erdos1160.RankFiveNonabelianFrattiniCount
import Erdos1160.NormalSylowTwoNilpotentComplementTail
import Erdos1160.SylowCore

/-!
# Extensions with a fixed marked Sylow two restriction

A marked extension on the Sylow two subgroup fixes the binary restriction of
the outer action. The odd Sylow restrictions bound the remaining possibilities.
A solvable odd Hall subgroup allows a single restricted action instead.
-/

@[expose] public section

namespace Erdos1160

private theorem card_odd_pSubgroup_outer_le_four_pow
    (N : Type) [Group N] [Finite N] {r : ℕ} (hN : Nat.card N = 2 ^ r)
    (p : ℕ) (S : Subgroup (MulAut N ⧸ innerRange N)) (hp : p.Prime) (hp2 : p ≠ 2)
    (hS : IsPGroup p S) : Nat.card S ≤ 4 ^ r := by
  let A := MulAut N ⧸ innerRange N
  let π : MulAut N →* A := QuotientGroup.mk' (innerRange N)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective (innerRange N)
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite A := Finite.of_surjective π hπ
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, hT⟩ := hS.exists_le_sylow
  obtain ⟨U, hU⟩ := Sylow.mapSurjective_surjective hπ p T
  have hcard : Nat.card T ≤ Nat.card U := by
    have hm : (T : Subgroup A) = U.1.map π := by rw [← hU, Sylow.coe_mapSurjective]
    change Nat.card (T : Subgroup A) ≤ Nat.card (U : Subgroup (MulAut N))
    rw [hm]
    exact Nat.le_of_dvd Nat.card_pos (U.1.card_map_dvd π)
  exact (Subgroup.card_le_of_le hT).trans
    (hcard.trans (card_sylow_odd_prime_mulAut_le_four_pow hp2 hN U))

private theorem fixed_sylow_two_restrict_count_of_hom_bound
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    {r : ℕ} (hN : Nat.card N = 2 ^ r) [Fact (Nat.Prime 2)]
    (P : Sylow 2 Q) {E₀ : Type*} [Group E₀] (R : GroupExtension N E₀ P)
    {B : ℕ} (hbound : ∀ ρ : P →* (MulAut N ⧸ innerRange N),
      Nat.card {φ : Q →* (MulAut N ⧸ innerRange N) // φ.comp P.toSubgroup.subtype = ρ} ≤ B) :
    gWith (fun E => ∃ S : GroupExtension N E Q, Nonempty ((S.restrict P).Equiv R))
      (Nat.card N * Nat.card Q) ≤ B := by
  classical
  let A := MulAut N ⧸ innerRange N
  obtain ⟨ρ, hρ⟩ := exists_extension_outer_action R
  let F : Set (Q →* A) := {φ | φ.comp P.toSubgroup.subtype = ρ}
  have hIndex : (Nat.card N).Coprime (P : Subgroup Q).index := by
    rw [hN]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left _
  refine (le_trans ?_ (gWith_extension_le_of_fixed_restrict_and_outer_actions N Q P hIndex R F)).trans
    (hbound ρ)
  apply Set.ncard_le_ncard _ (classesWith_finite _ _)
  apply Set.image_mono
  rintro E ⟨hE, S, ⟨e⟩⟩
  obtain ⟨φ, hφ⟩ := exists_extension_outer_action S
  refine ⟨hE, S, φ, ⟨e⟩, ?_, hφ⟩
  change φ.comp P.toSubgroup.subtype = ρ
  ext x
  obtain ⟨y, hy⟩ := (S.restrict P).rightHom_surjective x
  have hEy : S.rightHom (y : E) = (x : Q) := congrArg Subtype.val hy
  have hact : R.conjAct (e y) = S.conjAct (y : E) := by
    apply MulEquiv.ext
    intro n
    apply R.inl_injective
    rw [R.inl_conjAct_comm]
    have h : (S.restrict P).inl (S.conjAct (y : E) n) =
        y * (S.restrict P).inl n * y⁻¹ := Subtype.ext S.inl_conjAct_comm
    have he := congrArg (fun z => e z) h
    simpa only [map_mul, map_inv, e.map_inl] using he.symm
  change φ (x : Q) = ρ x
  rw [← hEy, hφ, ← hact, ← hρ, e.rightHom_map, hy]

/-- Count extensions of a binary kernel with a fixed marked Sylow two
restriction by the remaining outer actions. -/
theorem gWith_extension_le_of_fixed_sylow_two_restrict
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    {r : ℕ} (hN : Nat.card N = 2 ^ r) [Fact (Nat.Prime 2)]
    (P : Sylow 2 Q) {E₀ : Type*} [Group E₀] (R : GroupExtension N E₀ P) :
    gWith (fun E => ∃ S : GroupExtension N E Q, Nonempty ((S.restrict P).Equiv R))
      (Nat.card N * Nat.card Q) ≤
      Nat.card (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range) ^
        (oddPart (Nat.card Q)).primeFactors.card * (4 ^ r) ^ (oddPart (Nat.card Q)).primeFactorsList.length := by
  let A := MulAut N ⧸ innerRange N
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite A := Finite.of_surjective _ (QuotientGroup.mk'_surjective (innerRange N))
  exact fixed_sylow_two_restrict_count_of_hom_bound N Q hN P R fun ρ =>
    card_hom_with_fixed_sylow_two_le P ρ (4 ^ r) (card_odd_pSubgroup_outer_le_four_pow N hN)

private theorem card_outer_le_two_pow_square (N : Type) [Group N] [Finite N]
    {r : ℕ} (hN : Nat.card N = 2 ^ r) : Nat.card (MulAut N ⧸ innerRange N) ≤ 2 ^ (r ^ 2) := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  have hcard := Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (innerRange N))
  exact hcard.trans (by simpa only [pow_mul, pow_two] using card_mulAut_le_of_card_two_pow N hN)

/-- The fixed marked restriction count is at most a power of two controlled by
the distinct odd primes and their total multiplicity in the quotient order. -/
theorem gWith_extension_le_pow_of_fixed_sylow_two_restrict
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    {r : ℕ} (hN : Nat.card N = 2 ^ r) [Fact (Nat.Prime 2)]
    (P : Sylow 2 Q) {E₀ : Type*} [Group E₀] (R : GroupExtension N E₀ P) :
    gWith (fun E => ∃ S : GroupExtension N E Q, Nonempty ((S.restrict P).Equiv R))
      (Nat.card N * Nat.card Q) ≤
      2 ^ (r ^ 2 * (oddPart (Nat.card Q)).primeFactors.card +
        2 * r * (oddPart (Nat.card Q)).primeFactorsList.length) := by
  have hOut := card_outer_le_two_pow_square N hN
  apply (gWith_extension_le_of_fixed_sylow_two_restrict N Q hN P R).trans
  calc
    _ ≤ (2 ^ (r ^ 2)) ^ (oddPart (Nat.card Q)).primeFactors.card *
        (4 ^ r) ^ (oddPart (Nat.card Q)).primeFactorsList.length :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hOut _)
    _ = _ := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, mul_assoc 2 r]

/-- A solvable odd Hall subgroup of the quotient permits a single
conjugator in the count with prescribed marked Sylow two restriction. -/
theorem gWith_extension_le_of_fixed_sylow_two_restrict_of_solvable_hall
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    {r u q : ℕ} (hN : Nat.card N = 2 ^ r) (hQ : Nat.card Q = 2 ^ u * q)
    (hq : Odd q) (H : Subgroup Q) [Group.IsSolvable H] (hH : Nat.card H = q) [Fact (Nat.Prime 2)]
    (P : Sylow 2 Q) {E₀ : Type*} [Group E₀] (R : GroupExtension N E₀ P) :
    gWith (fun E => ∃ S : GroupExtension N E Q, Nonempty ((S.restrict P).Equiv R))
      (Nat.card N * Nat.card Q) ≤ 2 ^ (r ^ 2) * q ^ (2 * r) := by
  let A := MulAut N ⧸ innerRange N
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite A := Finite.of_surjective _ (QuotientGroup.mk'_surjective (innerRange N))
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P hQ hq.not_two_dvd_nat).1
  have hgen : H ⊔ (P : Subgroup Q) = ⊤ :=
    (Subgroup.isComplement'_of_coprime (H := H) (K := (P : Subgroup Q))
      (by rw [hH, hP, hQ, mul_comm])
      (by
        rw [hH, hP]
        exact Nat.prime_two.coprime_pow_of_not_dvd hq.not_two_dvd_nat)).sup_eq_top
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  apply fixed_sylow_two_restrict_count_of_hom_bound N Q hN P R
  intro ρ
  refine (card_hom_with_fixed_sylow_two_le_of_solvable_odd_subgroup P H hgen
    (hH.symm ▸ hq) ρ (4 ^ r) (card_odd_pSubgroup_outer_le_four_pow N hN)).trans ?_
  rw [hH]
  exact Nat.mul_le_mul (card_outer_le_two_pow_square N hN) (primary_action_product_weight_le r q hq0)

/-- A normal solvable odd Hall subgroup gives the fixed marked restriction
bound by the solvable Hall subgroup count. -/
theorem gWith_extension_le_of_fixed_sylow_two_restrict_of_normal_solvable_hall
    (N : Type) (Q : FiniteGrp.{0}) [Group N] [Finite N]
    {r u q : ℕ} (hN : Nat.card N = 2 ^ r) (hQ : Nat.card Q = 2 ^ u * q)
    (hq : Odd q) (hHall : HasNormalSolvable q Q) [Fact (Nat.Prime 2)]
    (P : Sylow 2 Q) {E₀ : Type*} [Group E₀] (R : GroupExtension N E₀ P) :
    gWith (fun E => ∃ S : GroupExtension N E Q, Nonempty ((S.restrict P).Equiv R))
      (Nat.card N * Nat.card Q) ≤ 2 ^ (r ^ 2) * q ^ (2 * r) := by
  obtain ⟨H, _, hHS, hH⟩ := hHall
  let : Group.IsSolvable H := hHS
  exact gWith_extension_le_of_fixed_sylow_two_restrict_of_solvable_hall N Q hN hQ hq H hH P R

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_le_of_fixed_sylow_two_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_le_of_fixed_sylow_two_restrict

/-- info: 'Erdos1160.gWith_extension_le_pow_of_fixed_sylow_two_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_le_pow_of_fixed_sylow_two_restrict

/-- info: 'Erdos1160.gWith_extension_le_of_fixed_sylow_two_restrict_of_solvable_hall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_le_of_fixed_sylow_two_restrict_of_solvable_hall

/-- info: 'Erdos1160.gWith_extension_le_of_fixed_sylow_two_restrict_of_normal_solvable_hall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_le_of_fixed_sylow_two_restrict_of_normal_solvable_hall

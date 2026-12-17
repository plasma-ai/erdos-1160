module

public import Erdos1160.CoprimeSylowAutomorphismProduct
public import Erdos1160.FixedSocleOuterCount
public import Erdos1160.PrimePowerSylowAutBound
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Prime parts of automorphism groups from compatible Sylow subgroups

An orbit on the tuples of Sylow subgroups has size at most the prime
part of the number of tuples. The stabilizer acts faithfully on the
chosen subgroups together.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Erdos1160

private theorem exists_stabilizer_index_le_prime_part
    {p : ℕ} [Fact p.Prime] {A : Type*} [Group A] [Finite A] (hA : IsPGroup p A)
    (X : Type*) [Finite X] [Nonempty X] [MulAction A X] :
    ∃ x : X, (MulAction.stabilizer A x).index ≤ p ^ (Nat.card X).factorization p := by
  classical
  let Ω := Quotient (MulAction.orbitRel A X)
  let : Fintype Ω := Fintype.ofFinite Ω
  let e := (Nat.card X).factorization p
  have hn : ¬ p ^ (e + 1) ∣ Nat.card X :=
    Nat.pow_succ_factorization_not_dvd Nat.card_pos.ne' Fact.out
  by_contra! h
  apply hn
  have hsum : Nat.card X = ∑ o : Ω, (MulAction.stabilizer A o.out).index := by
    exact (Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer A X)).trans Nat.card_sigma
  rw [hsum]
  apply Finset.dvd_sum
  intro o _
  obtain ⟨a, ha⟩ := hA.index (MulAction.stabilizer A o.out)
  have hlt := h o.out
  rw [ha] at hlt ⊢
  have he : e < a := by
    by_contra! hle
    exact (not_lt_of_ge (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hle)) hlt
  exact Nat.pow_dvd_pow p he

private theorem sylow_tuple_valuation_le {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] :
    (∏ q ∈ (Nat.card G).primeFactors, Nat.card (Sylow q G)).factorization p ≤
      ((Nat.card G).primeFactors.erase p).card * (Nat.card G).factorization p := by
  classical
  let I := (Nat.card G).primeFactors
  let w (q : ℕ) := (Nat.card (Sylow q G)).factorization p
  have hp : w p = 0 := Nat.factorization_eq_zero_of_not_dvd (not_dvd_card_sylow p G)
  have herase : (∑ q ∈ I.erase p, w q) = ∑ q ∈ I, w q := by
    by_cases h : p ∈ I
    · simpa [hp] using Finset.sum_erase_add I w h
    · rw [Finset.erase_eq_of_notMem h]
  rw [Nat.factorization_prod_apply (fun q _ => Nat.card_pos.ne')]
  change (∑ q ∈ I, w q) ≤ _
  rw [← herase]
  calc
    _ ≤ ∑ _ ∈ I.erase p, (Nat.card G).factorization p := by
      apply Finset.sum_le_sum
      intro q hq
      let : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)⟩
      let Q : Sylow q G := default
      exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
        (Q.card_dvd_index.trans Q.index_dvd_card) p
    _ = _ := by simp [I]

/-- Each orbit of Sylow tuples has a stabilizer acting by restriction on
its factors. One orbit pays at most one prime part of the group order
for each distinct prime other than the acting prime. -/
theorem card_sylow_mulAut_le_sylow_tuple_product
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : Sylow p (MulAut G)) (B : ℕ → ℕ)
    (hB : ∀ q ∈ (Nat.card G).primeFactors, ∀ (Q : Sylow q G)
      (T : Sylow p (MulAut Q)), Nat.card T ≤ B q) :
    Nat.card S ≤ p ^ (((Nat.card G).primeFactors.erase p).card * (Nat.card G).factorization p) *
      ∏ q ∈ (Nat.card G).primeFactors, B q := by
  classical
  let : Finite (MulAut G) :=
    Finite.of_injective (fun a : MulAut G => (a : G → G)) DFunLike.coe_injective
  let I := (Nat.card G).primeFactors
  let X := (q : I) → Sylow (q : ℕ) G
  let : MulDistribMulAction S G :=
    MulDistribMulAction.compHom G (S : Subgroup (MulAut G)).subtype
  let : Nonempty X := ⟨fun _ => default⟩
  obtain ⟨Q, hindex⟩ := exists_stabilizer_index_le_prime_part S.isPGroup' X
  let H := MulAction.stabilizer S Q
  have hstable (q : I) (s : H) {x : G} (hx : x ∈ (Q q : Subgroup G)) :
      (s.val : MulAut G) x ∈ (Q q : Subgroup G) := by
    change s.val • x ∈ (Q q : Subgroup G)
    have he := congrArg (fun R : X => (R q : Subgroup G))
      (MulAction.mem_stabilizer_iff.mp s.property)
    change (s.val • (Q q : Subgroup G)) = (Q q : Subgroup G) at he
    rw [← he]
    exact Subgroup.smul_mem_pointwise_smul x s.val (Q q) hx
  let restrict (q : I) : H →* MulAut (Q q) :=
    { toFun := fun s =>
        { toFun := fun x => ⟨(s.val : MulAut G) x, hstable q s x.property⟩
          invFun := fun x => ⟨((s⁻¹).val : MulAut G) x, hstable q s⁻¹ x.property⟩
          left_inv := fun x => Subtype.ext ((s.val : MulAut G).symm_apply_apply (x : G))
          right_inv := fun x => Subtype.ext ((s.val : MulAut G).apply_symm_apply (x : G))
          map_mul' := fun x y => Subtype.ext (map_mul (s.val : MulAut G) (x : G) (y : G)) }
      map_one' := by ext x; rfl
      map_mul' := by intro a b; ext x; rfl }
  have htarget (q : I) : ∃ T : Sylow p (MulAut (Q q)), (restrict q).range ≤ T := by
    exact ((S.isPGroup'.to_subgroup H).of_surjective (restrict q).rangeRestrict
      (restrict q).rangeRestrict_surjective).exists_le_sylow
  choose T hT using htarget
  let f (s : H) (q : I) : T q := ⟨restrict q s, hT q ⟨s, rfl⟩⟩
  have hf : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    apply Subtype.ext
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense (Subgroup.closure_univ (G := G))
    intro x _
    have hle : (⨆ q, (Q q : Subgroup G)) ≤
        ((s.val : MulAut G).toMonoidHom).eqLocus ((t.val : MulAut G).toMonoidHom) := by
      refine iSup_le fun q y hy => ?_
      exact congrArg (fun z : T q => ((z : MulAut (Q q)) ⟨y, hy⟩ : G)) (congrFun he q)
    exact hle (iSup_sylow_family_eq_top Q ▸ Subgroup.mem_top x)
  let (q : I) : Finite (MulAut (Q q)) :=
    Finite.of_injective (fun a : MulAut (Q q) => (a : Q q → Q q)) DFunLike.coe_injective
  have hH : Nat.card H ≤ ∏ q ∈ I, B q := by
    calc
      _ ≤ Nat.card (∀ q : I, T q) := Nat.card_le_card_of_injective f hf
      _ = ∏ q : I, Nat.card (T q) := Nat.card_pi
      _ ≤ ∏ q : I, B q := Finset.prod_le_prod fun q _ => hB q q.property (Q q) (T q)
      _ = _ := Finset.prod_coe_sort _ B
  have hX : Nat.card X = ∏ q ∈ I, Nat.card (Sylow q G) :=
    Nat.card_pi.trans (Finset.prod_coe_sort _ (fun q => Nat.card (Sylow q G)))
  rw [hX] at hindex
  exact H.index_mul_card.symm.le.trans (Nat.mul_le_mul
    (hindex.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (sylow_tuple_valuation_le (G := G)))) hH)

/-- The restriction cost at a single prime of the underlying group. -/
def sylowRestrictionBound (p q a : ℕ) : ℕ :=
  if q = p then p ^ a.choose 2 else sylowLinearBound p q a

/-- The full automorphism Sylow bound uses only the order of the group. -/
theorem card_sylow_mulAut_le_factorization_product
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (S : Sylow p (MulAut G)) :
    Nat.card S ≤ p ^ (((Nat.card G).primeFactors.erase p).card * (Nat.card G).factorization p) *
      ∏ q ∈ (Nat.card G).primeFactors, sylowRestrictionBound p q ((Nat.card G).factorization q) := by
  apply card_sylow_mulAut_le_sylow_tuple_product
  intro q hq Q T
  let : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  by_cases he : q = p
  · subst q
    simpa [sylowRestrictionBound] using card_sylow_mulAut_prime_pow_le_choose_two
      Q.card_eq_multiplicity T
  · rw [sylowRestrictionBound, ite_eq_right he]
    apply card_sylow_mulAut_le_of_prime_power he Q.card_eq_multiplicity T
    intro d hd
    rw [Matrix.card_GL_field (𝔽 := ZMod q), ZMod.card]
    have hprod : (∏ i : Fin d, (q ^ d - q ^ (i : ℕ))) =
        ∏ i ∈ Finset.range d, (q ^ d - q ^ i) :=
      Fin.prod_univ_eq_prod_range (fun i => q ^ d - q ^ i) d
    rw [hprod]
    unfold sylowLinearBound
    exact Finset.le_sup
      (f := fun d => p ^ (((Finset.range d).prod fun i => q ^ d - q ^ i).factorization p))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))

/-- For a centerless group, passing to outer automorphisms removes the
entire prime part of the order of the underlying group. -/
theorem card_sylow_outer_mul_prime_part_le_factorization_product
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hcenter : Subgroup.center G = ⊥)
    (U : Sylow p (OuterAutomorphismGroup G)) :
    Nat.card U * p ^ (Nat.card G).factorization p ≤
      p ^ (((Nat.card G).primeFactors.erase p).card * (Nat.card G).factorization p) *
        ∏ q ∈ (Nat.card G).primeFactors, sylowRestrictionBound p q ((Nat.card G).factorization q) := by
  classical
  let : Finite (MulAut G) :=
    Finite.of_injective (fun a : MulAut G => (a : G → G)) DFunLike.coe_injective
  have hconj : Function.Injective (MulAut.conj (G := G)) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro g hg
    rw [← hcenter]
    apply Subgroup.mem_center_iff.mpr
    intro x
    have hx := DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) x
    change g * x * g⁻¹ = x at hx
    exact (mul_inv_eq_iff_eq_mul.mp hx).symm
  let A := (MulAut.conj (G := G)).range
  let S : Sylow p (MulAut G) := default
  have hcard : Nat.card (MulAut G) = Nat.card (OuterAutomorphismGroup G) * Nat.card G := by
    have he := Nat.card_congr (MonoidHom.ofInjective hconj).toEquiv
    exact A.card_eq_card_quotient_mul_card_subgroup.trans
      (congrArg (Nat.card (OuterAutomorphismGroup G) * ·) he.symm)
  have hpart : Nat.card U * p ^ (Nat.card G).factorization p = Nat.card S := by
    rw [U.card_eq_multiplicity, S.card_eq_multiplicity, hcard,
      Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply, pow_add]
  exact hpart.le.trans (card_sylow_mulAut_le_factorization_product S)

end Erdos1160

/-- info: 'Erdos1160.card_sylow_outer_mul_prime_part_le_factorization_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_outer_mul_prime_part_le_factorization_product

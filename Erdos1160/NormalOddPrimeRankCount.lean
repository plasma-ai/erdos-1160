module

public import Erdos1160.NormalPrime
public import Erdos1160.NormalThreeRankCount

import Erdos1160.DihedralBinaryKernelCount

/-!
# Rank bounds for normal odd-prime extensions

An action of a binary complement on a cyclic prime-order kernel factors
through the Sylow two subgroup of the kernel's automorphism group.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- A complement class of rank `d` contributes at most the smaller of its
order and the `d`th power of the binary part of the automorphism group order. -/
theorem normal_prime_two_power_classes_le_sum_rank (p a : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) :
    gWith (HasNormalPrime p) (p * 2 ^ a) ≤
      ∑ d : Fin (a + 1), min (2 ^ a) ((2 ^ (p - 1).factorization 2) ^ d.val) *
        gWith (fun P => Group.rank P = d.val) (2 ^ a) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : p.Prime := Fact.out
  let N := CyclicPrime p
  have hN : Nat.card N = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : IsCyclic N := isCyclic_of_prime_card hN
  let e := IsCyclic.mulAutMulEquiv N
  let : IsMulCommutative (MulAut N) := e.symm.surjective.isMulCommutative
  let : Finite (MulAut N) := Finite.of_injective (fun u : MulAut N => (u : N → N))
    DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  have hS : Nat.card S = 2 ^ (p - 1).factorization 2 := by
    rw [S.card_eq_multiplicity, IsCyclic.card_mulAut, hN, Nat.totient_prime hp]
  let C (d : Fin (a + 1)) := classesWith (fun P => Group.rank P = d.val) (2 ^ a)
  let (d : Fin (a + 1)) : Finite (C d) := (classesWith_finite _ _).to_subtype
  let (d : Fin (a + 1)) : Fintype (C d) := Fintype.ofFinite _
  let P (d : Fin (a + 1)) (c : C d) : FiniteGrp.{0} := c.property.choose
  have hP (d : Fin (a + 1)) (c : C d) : Nat.card (P d c) = 2 ^ a :=
    c.property.choose_spec.1.1
  have hrank (d : Fin (a + 1)) (c : C d) : Group.rank (P d c) = d.val :=
    c.property.choose_spec.1.2
  have hcls (d : Fin (a + 1)) (c : C d) : cls (P d c) = c.val :=
    c.property.choose_spec.2
  let (d : Fin (a + 1)) (c : C d) : Finite (P d c →* S) :=
    Finite.of_injective (fun φ : P d c →* S => (φ : P d c → S)) DFunLike.coe_injective
  let (Q : Type) [Group Q] [Finite Q] (φ : Q →* MulAut N) : Finite (N ⋊[φ] Q) :=
    Finite.of_equiv (N × Q) SemidirectProduct.equivProd.symm
  let I := Σ d : Fin (a + 1), Σ c : C d, P d c →* S
  let code (i : I) := cls (FiniteGrp.of (N ⋊[S.toSubgroup.subtype.comp i.2.2] (P i.1 i.2.1)))
  have hcover : classesWith (HasNormalPrime p) (p * 2 ^ a) ⊆ Set.range code := by
    rintro c ⟨G, ⟨hG, K, hKnormal, hK⟩, hclsG⟩
    let : K.Normal := hKnormal
    have hidx : K.index = 2 ^ a := by
      have h := K.card_mul_index
      rw [hK, hG] at h
      exact Nat.mul_left_cancel hp.pos h
    have hcop : (Nat.card K).Coprime K.index := by
      rw [hK, hidx]
      exact (hp.coprime_iff_not_dvd.mpr (fun h =>
        hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one))).pow_right a
    obtain ⟨L, hL⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    let Q := FiniteGrp.of L
    have hQ : Nat.card Q = 2 ^ a := hL.symm.index_eq_card.symm.trans hidx
    let d : Fin (a + 1) := ⟨Group.rank Q, Nat.lt_succ_of_le (rank_le_of_card_two_pow Q hQ)⟩
    let cQ : C d := ⟨cls Q, Q, ⟨hQ, rfl⟩, rfl⟩
    obtain ⟨eQ⟩ := (cls_eq_iff Q (P d cQ)).1 (hcls d cQ).symm
    let eK : K ≃* N := mulEquivOfPrimeCardEq hK hN
    have hn : L ≤ Subgroup.normalizer (K : Set G) := K.normalizer_eq_top ▸ le_top
    let φ := K.normalizerMonoidHom.comp (Subgroup.inclusion hn)
    let ψ := (MulAut.congr eK).toMonoidHom.comp (φ.comp eQ.symm.toMonoidHom)
    have hψ : IsPGroup 2 ψ.range := IsPGroup.of_card_dvd_pow (n := a)
      (hP d cQ ▸ Subgroup.card_range_dvd ψ)
    let χ := ψ.codRestrict S (fun x => hψ.le_sylow_of_normal S ⟨x, rfl⟩)
    let u := (SemidirectProduct.mulEquivSubgroup hL).symm.trans
      (SemidirectProduct.congr' (φ₁ := φ) eK eQ)
    exact ⟨⟨d, cQ, χ⟩, ((cls_eq_iff _ _).2 ⟨u.symm⟩).trans hclsG⟩
  have hweight (d : Fin (a + 1)) (c : C d) :
      Nat.card (P d c →* S) ≤ min (2 ^ a) ((2 ^ (p - 1).factorization 2) ^ d.val) := by
    apply le_min
    · let : Finite (P d c →* MulAut N) := Finite.of_injective
        (fun φ : P d c →* MulAut N => (φ : P d c → MulAut N)) DFunLike.coe_injective
      let f (φ : P d c →* S) : P d c →* MulAut N := S.toSubgroup.subtype.comp φ
      have hf : Function.Injective f := fun _ _ h =>
        MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun h x)
      exact (Nat.card_le_card_of_injective f hf).trans
        ((card_actions_on_prime_le p (P d c)).trans_eq (hP d c))
    · simpa only [hS, hrank d c] using card_monoidHom_le_card_pow_rank (P d c) S
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ d : Fin (a + 1), ∑ c : C d, Nat.card (P d c →* S) := by
      simp only [I, Nat.card_sigma]
    _ ≤ ∑ d : Fin (a + 1), ∑ _ : C d, min (2 ^ a) ((2 ^ (p - 1).factorization 2) ^ d.val) :=
      Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun c _ => hweight d c
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
      rfl

/-- The normal order-seven subgroup branch has binary action weights. -/
theorem normal_seven_two_power_classes_le_sum_rank (a : ℕ) :
    gWith (HasNormalPrime 7) (7 * 2 ^ a) ≤
      ∑ d : Fin (a + 1), 2 ^ d.val * gWith (fun P => Group.rank P = d.val) (2 ^ a) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  apply (normal_prime_two_power_classes_le_sum_rank 7 a (by decide)).trans
  apply Finset.sum_le_sum
  intro d _
  have h : (2 : ℕ) ^ (7 - 1).factorization 2 = 2 := by decide +kernel
  rw [h]
  exact Nat.mul_le_mul_right _ (min_le_right _ _)

/-- The normal order-five subgroup branch has quaternary action weights,
bounded by the common complement order. -/
theorem normal_five_two_power_classes_le_sum_rank (a : ℕ) :
    gWith (HasNormalPrime 5) (5 * 2 ^ a) ≤
      ∑ d : Fin (a + 1), min (2 ^ a) (4 ^ d.val) *
        gWith (fun P => Group.rank P = d.val) (2 ^ a) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h : (2 : ℕ) ^ (5 - 1).factorization 2 = 4 := by decide +kernel
  simpa only [h] using normal_prime_two_power_classes_le_sum_rank 5 a (by decide)

end Erdos1160

/-- info: 'Erdos1160.normal_prime_two_power_classes_le_sum_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_prime_two_power_classes_le_sum_rank

/-- info: 'Erdos1160.normal_seven_two_power_classes_le_sum_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_seven_two_power_classes_le_sum_rank

/-- info: 'Erdos1160.normal_five_two_power_classes_le_sum_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_five_two_power_classes_le_sum_rank

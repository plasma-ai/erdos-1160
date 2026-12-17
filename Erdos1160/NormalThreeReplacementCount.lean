module

public import Erdos1160.NormalThreeReplacementExceptionalRefined
import Erdos1160.NormalThreeReplacementRigidity

/-!
# Counting classes by cyclic order-four replacement

The automorphism groups of the cyclic groups of orders three and four both
have order two. An isomorphism that recovers the action on the replacement
kernel therefore recovers the original group.
-/

@[expose] public section

namespace Erdos1160

open SemidirectProduct

/-- The automorphism groups of the two cyclic kernels are isomorphic. -/
noncomputable def cyclicFourActionEquiv :
    MulAut (CyclicPrime 3) ≃* MulAut (CyclicPrime 4) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hAut (p : ℕ) (hp : p = 3 ∨ p = 4) : Nat.card (MulAut (CyclicPrime p)) = 2 := by
    rcases hp with rfl | rfl <;>
      rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] <;> decide
  exact mulEquivOfPrimeCardEq (hAut 3 (Or.inl rfl)) (hAut 4 (Or.inr rfl))

/-- A normal cyclic subgroup of order three and a complement give the
specified semidirect product. -/
theorem exists_normal_three_semidirect {G : FiniteGrp.{0}} {a : ℕ}
    (R : FiniteGrp.{0} → Prop) (hG : Nat.card G = 3 * 2 ^ a)
    (h : HasNormalThreeWithComplement R G) :
    ∃ P : FiniteGrp.{0}, Nat.card P = 2 ^ a ∧ R P ∧
      ∃ φ : P →* MulAut (CyclicPrime 3), Nonempty (G ≃* (CyclicPrime 3 ⋊[φ] P)) := by
  obtain ⟨N, P, hNnormal, hN, hc, hR⟩ := h
  let : N.Normal := hNnormal
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard := hc.card_mul_card
  rw [hN, hG] at hcard
  have hP := Nat.mul_left_cancel (by decide : 0 < 3) hcard
  let eN : N ≃* CyclicPrime 3 := mulEquivOfPrimeCardEq hN (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  let φ := N.normalizerMonoidHom.comp
    (Subgroup.inclusion (show (P : Subgroup G) ≤ Subgroup.normalizer (N : Set G) from
      N.normalizer_eq_top ▸ le_top))
  let ψ := (MulAut.congr eN).toMonoidHom.comp (φ.comp (MulEquiv.refl P).symm.toMonoidHom)
  have e : G ≃* (CyclicPrime 3 ⋊[ψ] P) :=
    (mulEquivSubgroup hc).symm.trans (congr' (φ₁ := φ) eN (MulEquiv.refl P))
  exact ⟨FiniteGrp.of P, hP, hR, ψ, ⟨e⟩⟩

/-- A recoverable order-four replacement bounds the number of normal
Sylow-three classes with complements in the specified family. -/
theorem normal_three_le_by_cyclic_four_replacement (R : FiniteGrp.{0} → Prop) (a : ℕ)
    (hrecover : ∀ (P P' : FiniteGrp.{0}), R P' →
      ∀ (χ : P →* MulAut (CyclicPrime 4)) (χ' : P' →* MulAut (CyclicPrime 4)),
        ((CyclicPrime 4 ⋊[χ] P) ≃* (CyclicPrime 4 ⋊[χ'] P')) →
          ∃ e : P ≃* P', ∀ p, χ' (e p) = χ p) :
    gWith (HasNormalThreeWithComplement R) (3 * 2 ^ a) ≤
      gWith HasNormalCyclicFourOutsideFrattini (2 ^ (a + 2)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let τ := cyclicFourActionEquiv
  let X := classesWith (HasNormalThreeWithComplement R) (3 * 2 ^ a)
  have hrep (c : X) : ∃ (G P : FiniteGrp.{0}) (φ : P →* MulAut (CyclicPrime 3)),
      Nat.card P = 2 ^ a ∧ R P ∧ Nonempty (G ≃* (CyclicPrime 3 ⋊[φ] P)) ∧ cls G = c.val := by
    obtain ⟨G, ⟨hG, hR⟩, hc⟩ := c.property
    obtain ⟨P, hP, hRP, φ, e⟩ := exists_normal_three_semidirect R hG hR
    exact ⟨G, P, φ, hP, hRP, e, hc⟩
  choose G P φ hP hR hφ hcls using hrep
  let χ (c : X) : P c →* MulAut (CyclicPrime 4) := τ.toMonoidHom.comp (φ c)
  let (B : Type) [Group B] [Finite B] (α : B →* MulAut (CyclicPrime 4)) :
      Finite (CyclicPrime 4 ⋊[α] B) := Finite.of_equiv (CyclicPrime 4 × B) equivProd.symm
  let H (c : X) := FiniteGrp.of (CyclicPrime 4 ⋊[χ c] (P c))
  let Y := classesWith HasNormalCyclicFourOutsideFrattini (2 ^ (a + 2))
  let : Finite Y := classesWith_finite _ _
  have hH (c : X) : Nat.card (H c) = 2 ^ (a + 2) := by
    change Nat.card (CyclicPrime 4 ⋊[χ c] (P c)) = _
    rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, hP c, pow_add, Nat.mul_comm]
    rfl
  have hkernel (c : X) : HasNormalCyclicFourOutsideFrattini (H c) := by
    let r : CyclicPrime 4 := Multiplicative.ofAdd (1 : ZMod 4)
    have hr : orderOf r = 4 := ZMod.addOrderOf_one 4
    have htop : Subgroup.zpowers r = ⊤ := by
      apply (Subgroup.card_eq_iff_eq_top _).mp
      rw [Nat.card_zpowers, hr, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hn : (Subgroup.zpowers (inl (φ := χ c) r)).Normal := by
      rw [← MonoidHom.map_zpowers, htop, Subgroup.map_top, range_inl_eq_ker_rightHom]
      infer_instance
    exact ⟨inl r, (orderOf_injective inl inl_injective r).trans hr, hn,
      normal_cyclic_four_replacement_generator_not_mem_frattini (χ c)⟩
  let f (c : X) : Y := ⟨cls (H c), H c, ⟨hH c, hkernel c⟩, rfl⟩
  have hinj : Function.Injective f := by
    intro c d h
    obtain ⟨u⟩ := (cls_eq_iff (H c) (H d)).mp (congrArg Subtype.val h)
    obtain ⟨e, he⟩ := hrecover (P c) (P d) (hR d) (χ c) (χ d) u
    have hact (p : P c) : φ d (e p) = φ c p := τ.injective (he p)
    let v := SemidirectProduct.congr (φ₁ := φ c) (φ₂ := φ d)
      (MulEquiv.refl (CyclicPrime 3)) e (fun p => by rw [hact]; rfl)
    obtain ⟨gc⟩ := hφ c
    obtain ⟨gd⟩ := hφ d
    exact Subtype.ext ((hcls c).symm.trans (((cls_eq_iff _ _).mpr
      ⟨gc.trans (v.trans gd.symm)⟩).trans (hcls d)))
  exact Nat.card_le_card_of_injective f hinj

private theorem normal_three_le_cyclic_four_family_add_bound (a B₀ : ℕ)
    (hB : gWith (HasNormalThreeWithComplement HasNormalCyclicFourOutsideFrattini)
      (3 * 2 ^ (a + 1)) ≤ B₀) :
    gWith HasNormalThree (3 * 2 ^ (a + 1)) ≤
      gWith HasNormalCyclicFourOutsideFrattini (2 ^ (a + 3)) + B₀ := by
  let n := 3 * 2 ^ (a + 1)
  let R (P : FiniteGrp.{0}) :=
    ∀ C : Subgroup P, C.Normal → IsCyclic C → Nat.card C = 4 → C ≤ frattini P
  let A := classesWith (HasNormalThreeWithComplement R) n
  let B := classesWith (HasNormalThreeWithComplement HasNormalCyclicFourOutsideFrattini) n
  have hcover : classesWith HasNormalThree n ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, hthree⟩, rfl⟩
    obtain ⟨N, P, hNnormal, hN, hc, _⟩ := hasNormalThree_with_complement hG hthree
    by_cases hP : HasNormalCyclicFourOutsideFrattini (FiniteGrp.of P)
    · exact Or.inr ⟨G, ⟨hG, N, P, hNnormal, hN, hc, hP⟩, rfl⟩
    have hR : R (FiniteGrp.of P) := by
      intro C hCnormal hCcyclic hC₄
      obtain ⟨x, hx⟩ := C.isCyclic_iff_exists_zpowers_eq_top.mp hCcyclic
      have hx₄ : orderOf x = 4 := by rw [← Nat.card_zpowers, hx, hC₄]
      have hxΦ : x ∈ frattini (FiniteGrp.of P) := by
        by_contra h
        exact hP ⟨x, hx₄, hx ▸ hCnormal, h⟩
      exact hx ▸ Subgroup.zpowers_le.mpr hxΦ
    exact Or.inl ⟨G, ⟨hG, N, P, hNnormal, hN, hc, hR⟩, rfl⟩
  have hA : A.ncard ≤ gWith HasNormalCyclicFourOutsideFrattini (2 ^ (a + 3)) := by
    apply normal_three_le_by_cyclic_four_replacement
    intro P P' hP' χ χ' u
    exact normal_cyclic_four_recover_marked_complement_of_frattini χ χ' hP' u
  exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
    (classesWith_finite _ _))).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add hA hB))

/-- The recoverable replacements use only binary groups with the specified
order-four subgroup. The other normal Sylow-three groups have a count in
terms of binary groups at one exponent lower than the complement. -/
theorem normal_three_le_cyclic_four_family_add_exceptional (a : ℕ) :
    gWith HasNormalThree (3 * 2 ^ (a + 1)) ≤
      gWith HasNormalCyclicFourOutsideFrattini (2 ^ (a + 3)) + 2 ^ (3 * a + 1) * g (2 ^ a) :=
  normal_three_le_cyclic_four_family_add_bound a _ (normal_three_exceptional_complements_le a)

/-- The normal Sylow-three bound and the count of the other classes can share
the binary endpoint once the remaining classes fit outside the replacement family. -/
theorem g_three_mul_two_pow_le_of_normal_three_replacement_bound (a B : ℕ)
    (hnormal : gWith HasNormalThree (3 * 2 ^ a) ≤
      gWith HasNormalCyclicFourOutsideFrattini (2 ^ (a + 2)) + B)
    (hbudget : B +
      gWith (fun G => ¬ HasNormalThree G) (3 * 2 ^ a) ≤
        gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (a + 2))) :
    g (3 * 2 ^ a) ≤ g (2 ^ (a + 2)) := by
  have horiginal := g_eq_gWith_add_gWith HasNormalThree (n := 3 * 2 ^ a) (by
    rintro G H ⟨e⟩ ⟨N, hn, hc⟩
    exact ⟨N.map e.toMonoidHom, hn.map e.toMonoidHom e.surjective,
      (Nat.card_congr (e.subgroupMap N).symm.toEquiv).trans hc⟩)
  have htarget := g_eq_gWith_add_gWith HasNormalCyclicFourOutsideFrattini (n := 2 ^ (a + 2)) (by
    rintro G H ⟨e⟩ ⟨x, hx, hn, hΦ⟩
    refine ⟨e x, (e.orderOf_eq x).trans hx, ?_, ?_⟩
    · simpa only [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom] using
        hn.map e.toMonoidHom e.surjective
    · intro h
      have hm := frattini_le_comap_frattini_of_surjective
        (φ := e.symm.toMonoidHom) e.symm.surjective h
      exact hΦ (by simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply] using hm))
  omega

private theorem g_three_mul_two_pow_le_of_cyclic_four_replacement_bound (a B : ℕ)
    (hB : gWith (HasNormalThreeWithComplement HasNormalCyclicFourOutsideFrattini)
      (3 * 2 ^ (a + 1)) ≤ B)
    (hbudget : B +
      gWith (fun G => ¬ HasNormalThree G) (3 * 2 ^ (a + 1)) ≤
        gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (a + 3))) :
    g (3 * 2 ^ (a + 1)) ≤ g (2 ^ (a + 3)) :=
  g_three_mul_two_pow_le_of_normal_three_replacement_bound (a + 1) B
    (normal_three_le_cyclic_four_family_add_bound a B hB) hbudget

/-- After charging the recoverable replacements, the remaining classes must
fit in the binary groups without a normal cyclic order-four generator outside
their Frattini subgroup. -/
theorem g_three_mul_two_pow_le_of_cyclic_four_replacement_budget (a : ℕ)
    (hbudget : 2 ^ (3 * a + 1) * g (2 ^ a) +
      gWith (fun G => ¬ HasNormalThree G) (3 * 2 ^ (a + 1)) ≤
        gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (a + 3))) :
    g (3 * 2 ^ (a + 1)) ≤ g (2 ^ (a + 3)) :=
  g_three_mul_two_pow_le_of_cyclic_four_replacement_bound a _
    (normal_three_exceptional_complements_le a) hbudget

/-- Splitting the central square of an exceptional generator replaces the
single exceptional term by two counts at smaller dyadic orders. -/
theorem g_three_mul_two_pow_le_of_refined_cyclic_four_replacement_budget (a : ℕ)
    (hbudget : (2 ^ (2 * (a + 1) + 1) * g (2 ^ (a + 1)) + 2 ^ (2 * a + 1) * g (2 ^ a)) +
      gWith (fun G => ¬ HasNormalThree G) (3 * 2 ^ (a + 2)) ≤
        gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (a + 4))) :
    g (3 * 2 ^ (a + 2)) ≤ g (2 ^ (a + 4)) :=
  g_three_mul_two_pow_le_of_cyclic_four_replacement_bound (a + 1) _
    (normal_three_exceptional_complements_refined_le a) hbudget

end Erdos1160

/-- info: 'Erdos1160.normal_three_le_cyclic_four_family_add_exceptional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_le_cyclic_four_family_add_exceptional

/-- info: 'Erdos1160.g_three_mul_two_pow_le_of_cyclic_four_replacement_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_mul_two_pow_le_of_cyclic_four_replacement_budget

/-- info: 'Erdos1160.g_three_mul_two_pow_le_of_refined_cyclic_four_replacement_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_mul_two_pow_le_of_refined_cyclic_four_replacement_budget

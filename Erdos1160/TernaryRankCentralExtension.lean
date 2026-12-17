module

public import Erdos1160.CentralPresentationCount
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Rank
import Erdos1160.CentralPrimeSubgroup
import Erdos1160.GroupExtensionKernelCount
import Erdos1160.TernaryFrattiniRank
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Central extension steps at fixed ternary generator rank
-/

@[expose] public section

namespace Erdos1160

private theorem card_ternary_frattini_quotient_of_isPGroup {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 3 G) : Nat.card (G ⧸ frattini G) = 3 ^ Group.rank G := by
  obtain ⟨e⟩ := frattini_ternary_coordinates_rank hG
  rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_fun, Nat.card_fin, Nat.card_zmod]

/-- The ternary group whose generator rank equals its order exponent is
elementary abelian. -/
theorem mulEquiv_ternary_coordinates_of_card_eq_rank {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hG : Nat.card G = 3 ^ d) (hrank : Group.rank G = d) :
    Nonempty (G ≃* Multiplicative (Fin d → ZMod 3)) := by
  have hp : IsPGroup 3 G := IsPGroup.of_card hG
  obtain ⟨e⟩ := frattini_ternary_coordinates_rank hp
  have hcard := card_ternary_frattini_quotient_of_isPGroup hp
  let q := QuotientGroup.mk' (frattini G)
  have hbij : Function.Bijective q :=
    (Nat.bijective_iff_surjective_and_card q).mpr
      ⟨QuotientGroup.mk'_surjective _, hG.trans (hcard.trans (by rw [hrank])).symm⟩
  rw [hrank] at e
  exact ⟨(MulEquiv.ofBijective q hbij).trans e⟩

/-- At order `3^d`, at most one class has generator rank `d`. -/
theorem gWith_ternary_pow_rank_eq_self_le_one (d : ℕ) :
    gWith (fun G => Group.rank G = d) (3 ^ d) ≤ 1 := by
  let E := FiniteGrp.of (Multiplicative (Fin d → ZMod 3))
  have hcover : classesWith (fun G => Group.rank G = d) (3 ^ d) ⊆ {cls E} := by
    rintro _ ⟨G, ⟨hG, hR⟩, rfl⟩
    exact Set.mem_singleton_iff.mpr
      ((cls_eq_iff G E).mpr (mulEquiv_ternary_coordinates_of_card_eq_rank hG hR))
  exact (Set.ncard_le_ncard hcover (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- At rank strictly below the ternary order exponent, the Frattini subgroup
contains a central subgroup of order three. -/
theorem exists_central_three_le_frattini_of_rank_le {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hG : Nat.card G = 3 ^ (n + 1)) (hrank : Group.rank G ≤ n) :
    ∃ Z : Subgroup G, Nat.card Z = 3 ∧ Z ≤ Subgroup.center G ∧ Z ≤ frattini G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 G := IsPGroup.of_card hG
  let Φ := frattini G
  have hindex : Φ.index = 3 ^ Group.rank G :=
    Φ.index_eq_card.trans (card_ternary_frattini_quotient_of_isPGroup hp)
  have hΦ : Nat.card Φ = 3 ^ (n + 1 - Group.rank G) := by
    apply Nat.mul_right_cancel (m := 3 ^ Group.rank G) (by positivity)
    rw [← hindex, Φ.card_mul_index, hG, hindex, ← pow_add,
      Nat.sub_add_cancel (show Group.rank G ≤ n + 1 by omega)]
  have hdiv : 3 ∣ Nat.card Φ := by
    rw [hΦ]
    exact dvd_pow_self 3 (by omega)
  exact exists_central_prime_le_normal hp Φ hdiv

/-- Ranks below the ternary order exponent admit a central extension step
that decreases the order exponent by one and preserves the rank. -/
theorem exists_ternary_central_extension_frattini_same_rank {n : ℕ}
    (G : FiniteGrp.{0}) (hG : Nat.card G = 3 ^ (n + 1)) (hrank : Group.rank G ≤ n) :
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 3 ^ n ∧ Group.rank Q = Group.rank G ∧
      ∃ S : GroupExtension (Multiplicative (ZMod 3)) G Q,
        (∀ a x, Commute (S.inl a) x) ∧ S.inl.range ≤ frattini G := by
  obtain ⟨Z, hZ, hc, hΦ⟩ := exists_central_three_le_frattini_of_rank_le hG hrank
  let : Z.Normal := Subgroup.normal_of_le_center hc
  let Q := FiniteGrp.of (G ⧸ Z)
  have hQ : Nat.card Q = 3 ^ n := by
    have h := Z.card_mul_index
    rw [hZ, Z.index_eq_card, hG, pow_succ'] at h
    exact Nat.mul_left_cancel (by decide : 0 < 3) h
  have hR : Group.rank Q = Group.rank G := (rank_eq_rank_quotient_of_le_frattini Z hΦ).symm
  let e : Z ≃* Multiplicative (ZMod 3) :=
    mulEquivOfPrimeCardEq hZ (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  let S := extensionOfQuotient Z (MulEquiv.refl (G ⧸ Z))
  refine ⟨Q, hQ, hR, changeKernel e.symm S, fun a x => ?_, ?_⟩
  · exact (Subgroup.mem_center_iff.mp (hc (e.symm a).property) x).symm
  · change (Z.subtype.comp e.symm.toMonoidHom).range ≤ frattini G
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.symm.surjective,
      Subgroup.map_top, Subgroup.range_subtype]
    exact hΦ

/-- The central extension step over a quotient of the same generator rank. -/
theorem exists_ternary_central_extension_same_rank {n : ℕ}
    (G : FiniteGrp.{0}) (hG : Nat.card G = 3 ^ (n + 1)) (hrank : Group.rank G ≤ n) :
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 3 ^ n ∧ Group.rank Q = Group.rank G ∧
      HasCentralExtension (Multiplicative (ZMod 3)) Q G := by
  obtain ⟨Q, hQ, hR, S, hcomm, _⟩ := exists_ternary_central_extension_frattini_same_rank G hG hrank
  exact ⟨Q, hQ, hR, S, hcomm⟩

/-- info: 'Erdos1160.exists_ternary_central_extension_same_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ternary_central_extension_same_rank

end Erdos1160

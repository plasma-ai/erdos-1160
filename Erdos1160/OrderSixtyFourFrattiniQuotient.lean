module

public import Erdos1160.CentralPrimeSubgroup
public import Erdos1160.CentralTwoCoordinates
public import Erdos1160.FrattiniCoordinates

import Mathlib.GroupTheory.IndexNormal

/-!
# Central Frattini quotients at order sixty-four

A central subgroup of order two in the Frattini subgroup preserves the generator
rank upon quotienting. Its extension coordinates have a nonzero factor set.
-/

@[expose] public section

namespace Erdos1160

/-- A group of order sixty-four and generator rank at most four has a central
subgroup of order two in its Frattini subgroup whose quotient has the same rank. -/
theorem order_sixty_four_central_frattini_quotient {H : Type*} [Group H] [Finite H]
    (hH : Nat.card H = 64) (hr : Group.rank H ≤ 4) :
    ∃ Z : Subgroup H, ∃ hcenter : Z ≤ Subgroup.center H,
      letI := Subgroup.normal_of_le_center hcenter
      Nat.card Z = 2 ∧ Z ≤ frattini H ∧ Nat.card (H ⧸ Z) = 32 ∧
        Group.rank (H ⧸ Z) = Group.rank H := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 H := IsPGroup.of_card (show Nat.card H = 2 ^ 6 from hH)
  let F := frattini H
  have hFdiv : 2 ∣ Nat.card F := by
    obtain ⟨s, hs⟩ := (hP.to_subgroup F).exists_card_eq
    rcases s with _ | s
    · have hindex := F.card_mul_index
      rw [hs, pow_zero, one_mul, F.index_eq_card,
        card_frattini_quotient_two_pow_rank hP, hH] at hindex
      have hle : 2 ^ Group.rank H ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hr
      omega
    · rw [hs, pow_succ]
      exact dvd_mul_left 2 (2 ^ s)
  obtain ⟨Z, hZ, hcenter, hZF⟩ := exists_central_prime_le_normal hP F hFdiv
  let : Z.Normal := Subgroup.normal_of_le_center hcenter
  refine ⟨Z, hcenter, hZ, hZF, ?_, (rank_eq_rank_quotient_of_le_frattini Z hZF).symm⟩
  have hindex := Z.card_mul_index
  rw [hZ, Z.index_eq_card, hH] at hindex
  omega

private theorem frattini_centralTwo_eq_bot : frattini CentralTwo = ⊥ := by
  have hcard : Nat.card CentralTwo = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  apply bot_unique
  apply frattini_le_coatom
  apply Subgroup.isCoatom_of_index_prime
  rw [Subgroup.index_bot, hcard]
  exact Nat.prime_two

/-- In coordinates over a quotient by a central Frattini subgroup of order two,
the factor set is nonzero and vanishes on the pairs specified by the quotient words. -/
theorem centralTwo_coordinates_of_frattini_quotient {H Q : Type*} [gH : Group H] [Group Q]
    (Z : Subgroup H) [Z.Normal] (hZ : Nat.card Z = 2) (hcenter : Z ≤ Subgroup.center H)
    (hF : Z ≤ frattini H) (v : H ⧸ Z ≃* Q) (words : Q → List Q)
    (hw : ∀ q, (words q).prod = q) (h1 : words 1 = []) :
    ∃ (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c),
      c ≠ 0 ∧ (∀ a b, words (a * b) = words a ++ words b → c a b = 0) ∧
        ∃ e : @MulEquiv (Q × ZMod 2) H (centralTwoGroup c hc).toMul gH.toMul,
          ∀ x, v (QuotientGroup.mk' Z (e x)) = x.1 := by
  let S := centralTwoExtensionOfQuotient Z hZ v
  have hS : S.inl.range ≤ Subgroup.center H := by
    rw [centralTwoExtensionOfQuotient_range]
    exact hcenter
  obtain ⟨c, hc, hz, e, he⟩ := centralTwo_coordinates_of_words S hS words hw h1
  refine ⟨c, hc, ?_, hz, e, he⟩
  intro hzero
  let : Mul (Q × ZMod 2) := (centralTwoGroup c hc).toMul
  let χ : H →* CentralTwo := MonoidHom.mk' (fun x => Multiplicative.ofAdd (e.symm x).2)
    fun a b => by
      apply Multiplicative.toAdd.injective
      change (e.symm (a * b)).2 = (e.symm a).2 + (e.symm b).2
      rw [e.symm.map_mul]
      change (centralTwoProduct c (e.symm a) (e.symm b)).2 = _
      simp [centralTwoProduct, hzero]
  have hχ : Function.Surjective χ := by
    intro u
    refine ⟨e (1, Multiplicative.toAdd u), ?_⟩
    change Multiplicative.ofAdd (e.symm (e (1, Multiplicative.toAdd u))).2 = u
    rw [e.symm_apply_apply]
    exact ofAdd_toAdd u
  have hker : frattini H ≤ χ.ker := by
    have h := frattini_le_comap_frattini_of_surjective hχ
    rw [frattini_centralTwo_eq_bot] at h
    intro x hx
    exact Subgroup.mem_bot.mp (h hx)
  have hxZ : e (1, 1) ∈ Z := by
    have hx := he (1, 1)
    change v (QuotientGroup.mk' Z (e (1, 1))) = 1 at hx
    exact (QuotientGroup.eq_one_iff _).mp (v.injective (hx.trans v.map_one.symm))
  have hx : χ (e (1, 1)) = 1 := hker (hF hxZ)
  change Multiplicative.ofAdd (e.symm (e (1, 1))).2 = 1 at hx
  rw [e.symm_apply_apply] at hx
  exact one_ne_zero (congrArg Multiplicative.toAdd hx)

end Erdos1160

/-- info: 'Erdos1160.order_sixty_four_central_frattini_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_sixty_four_central_frattini_quotient

/-- info: 'Erdos1160.centralTwo_coordinates_of_frattini_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralTwo_coordinates_of_frattini_quotient

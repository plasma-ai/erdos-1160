module

public import Erdos1160.SylowCore
public import Mathlib.Data.Set.Card

@[expose] public section

namespace Erdos1160

/-- When the Sylow `p`-subgroups have order `p`, their nonidentity elements
are disjoint and have order `p`. -/
theorem sylow_card_mul_pred_le_card_orderOf {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hcard : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p) :
    Nat.card (Sylow p G) * (p - 1) ≤ Nat.card {g : G // orderOf g = p} := by
  classical
  let A := Σ P : Sylow p G, {x : P // x ≠ 1}
  have hord (P : Sylow p G) (x : {x : P // x ≠ 1}) : orderOf (x.1 : G) = p := by
    have hd := (P : Subgroup G).orderOf_dvd_natCard x.1.property
    rw [hcard P] at hd
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hd with h | h
    · exact (x.property (Subtype.ext (orderOf_eq_one_iff.mp h))).elim
    · exact h
  let f (x : A) : {g : G // orderOf g = p} := ⟨x.2.1, hord x.1 x.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨P, x⟩ ⟨Q, y⟩ h
    have he : (x.1 : G) = (y.1 : G) := congrArg Subtype.val h
    have hpx : Subgroup.zpowers (x.1 : G) = (P : Subgroup G) := by
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.1.property)
      rw [Nat.card_zpowers, hord P x, hcard P]
    have hqy : Subgroup.zpowers (y.1 : G) = (Q : Subgroup G) := by
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr y.1.property)
      rw [Nat.card_zpowers, hord Q y, hcard Q]
    have hPQ : P = Q := Sylow.ext (hpx.symm.trans ((congrArg Subgroup.zpowers he).trans hqy))
    subst Q
    exact congrArg (Sigma.mk P) (Subtype.ext (Subtype.ext he))
  have hA : Nat.card A = Nat.card (Sylow p G) * (p - 1) := by
    have hlocal (P : Sylow p G) : Nat.card {x : P // x ≠ 1} = p - 1 := by
      let s : Set P := {1}
      have h := Set.ncard_compl s
      rw [Set.ncard_singleton, hcard P] at h
      exact h
    let : Fintype (Sylow p G) := Fintype.ofFinite _
    let (P : Sylow p G) : Fintype {x : P // x ≠ 1} := Fintype.ofFinite _
    rw [show A = (Σ P : Sylow p G, {x : P // x ≠ 1}) from rfl,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [← Nat.card_eq_fintype_card, hlocal]
  exact hA ▸ Nat.card_le_card_of_injective f hinj

/-- With eight Sylow seven subgroups in a group of order 56, at most eight
of the group elements have order different from seven. -/
theorem card_orderOf_ne_seven_le_of_card_eq_fiftySix {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 56) (hS : Nat.card (Sylow 7 G) = 8) :
    Nat.card {g : G // orderOf g ≠ 7} ≤ 8 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard (P : Sylow 7 G) : Nat.card (P : Subgroup G) = 7 :=
    (sylow_card_index_of_card_eq_two_pow_mul_prime P (by decide) (a := 3) hG).1
  have h := sylow_card_mul_pred_le_card_orderOf hcard
  rw [hS] at h
  have hadd := Set.ncard_add_ncard_compl ({g : G | orderOf g = 7} : Set G)
  change Nat.card {g : G // orderOf g = 7} + Nat.card {g : G // orderOf g ≠ 7} = Nat.card G at hadd
  omega

end Erdos1160

/-- info: 'Erdos1160.card_orderOf_ne_seven_le_of_card_eq_fiftySix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_orderOf_ne_seven_le_of_card_eq_fiftySix

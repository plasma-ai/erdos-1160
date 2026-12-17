module

public import Erdos1160.PrimeSylowElements
public import Erdos1160.SylowCore

/-!
# Incompatible element counts at order 1560

A commuting involution for each Sylow three subgroup produces order-six
elements whose squares recover that Sylow subgroup.
-/

@[expose] public section

namespace Erdos1160

private theorem sylow_three_card_mul_two_le_card_order_six {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hP : ∀ P : Sylow 3 G, Nat.card P = 3)
    (hC : ∀ P : Sylow 3 G, ∃ t : G, orderOf t = 2 ∧ t ∈ Subgroup.centralizer (P : Set G)) :
    Nat.card (Sylow 3 G) * 2 ≤ Nat.card {x : G // orderOf x = 6} := by
  classical
  choose t ht htC using hC
  let A := Σ P : Sylow 3 G, {x : P // x ≠ 1}
  have hord (P : Sylow 3 G) (x : {x : P // x ≠ 1}) : orderOf (x.1 : G) = 3 := by
    have hd := (P : Subgroup G).orderOf_dvd_natCard x.1.property
    rw [hP P] at hd
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact (x.property (Subtype.ext (orderOf_eq_one_iff.mp h))).elim
    · exact h
  have hcomm (P : Sylow 3 G) (x : {x : P // x ≠ 1}) : Commute (x.1 : G) (t P) :=
    Subgroup.mem_centralizer_iff.mp (htC P) x.1 x.1.property
  let f (a : A) : {x : G // orderOf x = 6} := ⟨(a.2.1 : G) * t a.1, by
    rw [(hcomm a.1 a.2).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hord, ht]; decide),
      hord, ht]⟩
  have hsquare (P : Sylow 3 G) (x : {x : P // x ≠ 1}) :
      (((x.1 : G) * t P) ^ 2) = (x.1 : G) ^ 2 := by
    rw [(hcomm P x).mul_pow, ← ht P, pow_orderOf_eq_one, mul_one]
  have hrecover (P : Sylow 3 G) (x : {x : P // x ≠ 1}) : (((x.1 : G) ^ 2) ^ 2) = (x.1 : G) := by
    have hcube : (x.1 : G) ^ 3 = 1 := by
      simpa only [hord P x] using pow_orderOf_eq_one (x.1 : G)
    rw [← pow_mul, show (2 : ℕ) * 2 = 3 + 1 by decide, pow_add, hcube, one_mul, pow_one]
  have hgen (P : Sylow 3 G) (x : {x : P // x ≠ 1}) :
      Subgroup.zpowers (x.1 : G) = (P : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.1.property)
    rw [Nat.card_zpowers, hord P x, hP P]
  have hf : Function.Injective f := by
    rintro ⟨P, x⟩ ⟨Q, y⟩ h
    have he : (x.1 : G) * t P = (y.1 : G) * t Q := congrArg Subtype.val h
    have hsq := congrArg (· ^ 2) he
    rw [hsquare P x, hsquare Q y] at hsq
    have hxy := congrArg (· ^ 2) hsq
    rw [hrecover P x, hrecover Q y] at hxy
    have hPQ : P = Q := Sylow.ext ((hgen P x).symm.trans ((congrArg Subgroup.zpowers hxy).trans (hgen Q y)))
    subst Q
    exact congrArg (Sigma.mk P) (Subtype.ext (Subtype.ext hxy))
  have hA : Nat.card A = Nat.card (Sylow 3 G) * 2 := by
    have hlocal (P : Sylow 3 G) : Nat.card {x : P // x ≠ 1} = 2 := by
      have h := Set.ncard_compl ({1} : Set P)
      rw [Set.ncard_singleton, hP P] at h
      exact h
    let : Fintype (Sylow 3 G) := Fintype.ofFinite _
    let (P : Sylow 3 G) : Fintype {x : P // x ≠ 1} := Fintype.ofFinite _
    rw [show A = (Σ P : Sylow 3 G, {x : P // x ≠ 1}) from rfl,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [← Nat.card_eq_fintype_card, hlocal]
  exact hA ▸ Nat.card_le_card_of_injective f hf

/-- These three Sylow counts and commuting involutions give at least 1624
elements, which is impossible at order 1560. -/
theorem false_of_order1560_sylow_counts {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] [Fact (Nat.Prime 5)] [Fact (Nat.Prime 13)]
    (hG : Nat.card G = 1560) (h3 : Nat.card (Sylow 3 G) = 130)
    (h5 : Nat.card (Sylow 5 G) = 156) (h13 : Nat.card (Sylow 13 G) = 40)
    (hC : ∀ P : Sylow 3 G, ∃ t : G, orderOf t = 2 ∧ t ∈ Subgroup.centralizer (P : Set G)) : False := by
  classical
  have hc3 (P : Sylow 3 G) : Nat.card (P : Subgroup G) = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 520) hG (by decide)).1
  have hc5 (P : Sylow 5 G) : Nat.card (P : Subgroup G) = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 312) hG (by decide)).1
  have hc13 (P : Sylow 13 G) : Nat.card (P : Subgroup G) = 13 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 120) hG (by decide)).1
  let A (k : ℕ) : Set G := {x | orderOf x = k}
  have hA3 : 260 ≤ (A 3).ncard := by
    rw [← Nat.card_coe_set_eq]
    change 260 ≤ Nat.card {x : G // orderOf x = 3}
    simpa only [h3, Nat.reduceSub, Nat.reduceMul] using sylow_card_mul_pred_le_card_orderOf hc3
  have hA5 : 624 ≤ (A 5).ncard := by
    rw [← Nat.card_coe_set_eq]
    change 624 ≤ Nat.card {x : G // orderOf x = 5}
    simpa only [h5, Nat.reduceSub, Nat.reduceMul] using sylow_card_mul_pred_le_card_orderOf hc5
  have hA6 : 260 ≤ (A 6).ncard := by
    rw [← Nat.card_coe_set_eq]
    change 260 ≤ Nat.card {x : G // orderOf x = 6}
    simpa only [h3, Nat.reduceMul] using sylow_three_card_mul_two_le_card_order_six hc3 hC
  have hA13 : 480 ≤ (A 13).ncard := by
    rw [← Nat.card_coe_set_eq]
    change 480 ≤ Nat.card {x : G // orderOf x = 13}
    simpa only [h13, Nat.reduceSub, Nat.reduceMul] using sylow_card_mul_pred_le_card_orderOf hc13
  have hd {p q : ℕ} (hpq : p ≠ q) : Disjoint (A p) (A q) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hpq (hx.symm.trans hy)
  have hd1 : Disjoint (A 3) (A 5) := hd (by decide)
  have hd2 : Disjoint (A 3 ∪ A 5) (A 6) :=
    disjoint_sup_left.mpr ⟨hd (by decide), hd (by decide)⟩
  have hd3 : Disjoint ((A 3 ∪ A 5) ∪ A 6) (A 13) :=
    disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨hd (by decide), hd (by decide)⟩, hd (by decide)⟩
  have ha := Set.ncard_add_ncard_compl (((A 3 ∪ A 5) ∪ A 6) ∪ A 13)
  rw [Set.ncard_union_eq hd3, Set.ncard_union_eq hd2, Set.ncard_union_eq hd1, hG] at ha
  omega

end Erdos1160

/-- info: 'Erdos1160.false_of_order1560_sylow_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.false_of_order1560_sylow_counts

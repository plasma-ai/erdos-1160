module

public import Erdos1160.Order29120Two
public import Erdos1160.PrimeCycleCentralizerBudget
import Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order3960RadicalQuotients

/-!
# The action on the Sylow two-subgroups at order 29120

An element of order seven fixes at least two points. An involution
inverting it fixes at most one. Choose a fixed point moved by the
involution and label the other points by the regular Sylow subgroup.
-/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order29120

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

theorem faithful (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G) :
    Function.Injective (toPermHom G (Sylow 2 G)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact injective_sylow_action_of_simple (by rw [two_count hG hns]; decide)

omit [IsSimpleGroup G] [Fintype G] in
private theorem involution_fix {j : G} (hj : orderOf j = 2) {P : Sylow 2 G}
    (hf : j • P = P) : j ∈ P := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (zpowers j) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, hj, pow_one])
  have h : j ∈ zpowers j ⊓ normalizer (P : Set G) :=
    ⟨mem_zpowers j, Sylow.smul_eq_iff_mem_normalizer.mp hf⟩
  rw [hp.inf_normalizer_sylow P] at h
  exact h.2

theorem generators (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G) :
    ∃ (P : Sylow 2 G) (a j : G), orderOf a = 7 ∧ j * a * j⁻¹ = a⁻¹ ∧
      a • P = P ∧ j • P ≠ P ∧ a • (j • P) = j • P := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let R : Sylow 7 G := default
  obtain ⟨hR, hC, hN⟩ := seven hG hns R
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := R) 7 (by rw [hR])
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (R : Set G)) 2
    (by rw [hN]; decide)
  let a : G := b
  let j : G := y
  have ha : orderOf a = 7 := (Subgroup.orderOf_coe b).trans hb
  have hj : orderOf j = 2 := (Subgroup.orderOf_coe y).trans hy
  have hnj : j ∉ centralizer (R : Set G) := by
    intro h
    have h' := (centralizer (R : Set G)).orderOf_dvd_natCard h
    rw [hC, hj] at h'
    exact (by decide : ¬ 2 ∣ 7) h'
  have hs : j ^ 2 = 1 := hj ▸ pow_orderOf_eq_one j
  have hi : j * a * j⁻¹ = a⁻¹ :=
    ((involution_centralizes_or_inverts_prime_subgroup R.toSubgroup hR hs y.property).resolve_left
      hnj) a b.property
  let f := toPermHom G (Sylow 2 G)
  have ho : orderOf (f a) = 7 := (orderOf_injective f (faithful hG hns) a).trans ha
  obtain ⟨k, hk, _⟩ := nat_card_centralizer_of_prime_order (f a) ho
  rw [two_count hG hns] at hk
  have hex : ∃ P : Sylow 2 G, a • P = P ∧ j • P ≠ P := by
    by_contra! hn
    have hsub : Subsingleton (Function.fixedPoints (f a)) := by
      refine ⟨fun P Q => Subtype.ext ?_⟩
      exact two_intersection hG hns (involution_fix hj (hn P P.property))
        (involution_fix hj (hn Q Q.property)) (by intro h; rw [h, orderOf_one] at hj; contradiction)
    have := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨P, hp, hm⟩ := hex
  refine ⟨P, a, j, ha, hi, hp, hm, ?_⟩
  have he : a * j = j * a⁻¹ := by
    have hh := congrArg Inv.inv hi
    rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv] at hh
    exact (mul_inv_eq_iff_eq_mul.mp (by rw [mul_assoc]; exact hh)).symm
  rw [← mul_smul, he, mul_smul, inv_smul_eq_iff.mpr hp.symm]

theorem coordinates (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G)
    {P Q : Sylow 2 G} (hQ : Q ≠ P) {R : Type} [Group R] (e : R ≃* P) :
    ∃ f : Option R ≃ Sylow 2 G, f none = P ∧ ∀ x, f (some x) = (e x : G) • Q := by
  let : Finite R := Finite.of_injective e e.injective
  let f : Option R → Sylow 2 G
    | none => P
    | some x => (e x : G) • Q
  have hf (x : R) : (e x : G) • P = P :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer (e x).property)
  have hne (x : R) : (e x : G) • Q ≠ P := fun h =>
    hQ (MulAction.injective (e x : G) (h.trans (hf x).symm))
  have hinj : Function.Injective f := by
    rintro (_ | x) (_ | y) h
    · rfl
    · exact (hne y h.symm).elim
    · exact (hne x h).elim
    · have hfix : ((e y : G)⁻¹ * (e x : G)) • Q = Q := by
        rw [mul_smul, inv_smul_eq_iff]
        exact h
      have hm : (e y : G)⁻¹ * (e x : G) ∈ P.toSubgroup ⊓ normalizer (Q : Set G) :=
        ⟨P.toSubgroup.mul_mem (P.toSubgroup.inv_mem (e y).property) (e x).property,
          Sylow.smul_eq_iff_mem_normalizer.mp hfix⟩
      rw [P.isPGroup'.inf_normalizer_sylow Q] at hm
      have he : (e y : G)⁻¹ * (e x : G) = 1 :=
        Classical.byContradiction fun hn =>
          hQ (two_intersection hG hns (P := Q) (Q := P) hm.2 hm.1 hn)
      exact congrArg some (e.injective (Subtype.ext (inv_mul_eq_one.mp he).symm))
  have hc : Nat.card (Option R) = Nat.card (Sylow 2 G) := by
    rw [Finite.card_option, Nat.card_congr e.toEquiv, two_card hG, two_count hG hns]
  let g := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, hc⟩)
  exact ⟨g, rfl, fun _ => rfl⟩

end Erdos1160.Order29120

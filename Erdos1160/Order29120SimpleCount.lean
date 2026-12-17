module

public import Erdos1160.Order29120Model
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.DihedralRotationFiber
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderSixtyFourRankTwoDeduplicated

/-!
# Simple groups of order 29120

For each isomorphism class of Sylow two-subgroups, the automorphism
of order seven has at most 64^6 choices. Each such permutation has
two fixed points and nine cycles of length seven. The inverters form
a coset of its centralizer, of order 2 · 7^9 · 9!.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order29120

private def inverterBound : ℕ := 2 * 7 ^ 9 * Nat.factorial 9

private theorem card_inverters (R : FiniteGrp.{0}) (hR : Nat.card R = 64)
    (b : MulAut R) : Nat.card {j : Perm (Option R) // Admissible b j} ≤ inverterBound := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases h : Nonempty {j : Perm (Option R) // Admissible b j}
  · obtain ⟨⟨_, h₇, hf, _⟩⟩ := h
    obtain ⟨k, hk, hc⟩ := nat_card_centralizer_of_prime_order (actor b) h₇
    rw [Finite.card_option, hR] at hk
    have he : Nat.card (Function.fixedPoints (actor b)) = 2 := by omega
    have he' : k = 9 := by omega
    let f (j : {j : Perm (Option R) // Admissible b j}) :
        {j : Perm (Option R) // j * actor b * j⁻¹ = (actor b)⁻¹} := ⟨j, j.property.2.2⟩
    refine (Nat.card_le_card_of_injective f
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))).trans
      ((card_inverters_le_card_centralizer (actor b)).trans ?_)
    rw [hc, he, he']
    exact le_rfl
  · let : IsEmpty {j : Perm (Option R) // Admissible b j} := not_nonempty_iff.mp h
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

private theorem model_bound (R : FiniteGrp.{0}) (hR : Nat.card R = 64) :
    gWith (fun G => Modeled R G) 29120 ≤ 64 ^ 6 * inverterBound := by
  classical
  let : Finite (MulAut R) :=
    Finite.of_injective (fun a : MulAut R => (a : R → R)) DFunLike.coe_injective
  let : Fintype (MulAut R) := Fintype.ofFinite _
  let D := Σ a : MulAut R, {j : Perm (Option R) // Admissible a j}
  let f (d : D) := cls (FiniteGrp.of (model d.1 d.2.val))
  have hsub : classesWith (fun G => Modeled R G) 29120 ⊆ Set.range f := by
    rintro _ ⟨G, ⟨_, a, j, h, he⟩, rfl⟩
    exact ⟨⟨a, j, h⟩, ((cls_eq_iff G (FiniteGrp.of (model a j))).mpr he).symm⟩
  refine (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_surjective (Set.rangeFactorization f)
    Set.rangeFactorization_surjective).trans ?_
  have ha : Nat.card (MulAut R) ≤ 64 ^ 6 := card_mulAut_le_of_card_two_pow R (a := 6) hR
  calc
    Nat.card D = ∑ a : MulAut R, Nat.card {j : Perm (Option R) // Admissible a j} := Nat.card_sigma
    _ ≤ ∑ _a : MulAut R, inverterBound := Finset.sum_le_sum fun a _ => card_inverters R hR a
    _ = Nat.card (MulAut R) * inverterBound := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ ha

theorem gWith_order29120_simple_le :
    gWith (fun G => IsSimpleGroup G) 29120 ≤ 2 ^ 89 := by
  classical
  let C := cls '' {G : FiniteGrp.{0} | Nat.card G = 64}
  let : Finite C := (classes_finite 64).to_subtype
  let : Fintype C := Fintype.ofFinite _
  have rep (c : C) : ∃ R : FiniteGrp.{0}, Nat.card R = 64 ∧ cls R = c.val := c.property
  let R (c : C) := (rep c).choose
  let F (c : C) (G : FiniteGrp.{0}) := Modeled (R c) G
  have cover := Higman.gWith_le_sum_of_order_cover (P := fun G => IsSimpleGroup G) F
    (n := 29120) (by
      intro G hG hs
      let : IsSimpleGroup G := hs
      let : Fintype G := Fintype.ofFinite _
      have hns : ¬ Group.IsSolvable G := by
        intro h
        let : IsMulCommutative G :=
          isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
        have hp := IsSimpleGroup.prime_card (α := G)
        rw [hG] at hp
        exact (hp.odd_of_ne_two (by decide)).not_two_dvd_nat (by decide)
      obtain ⟨P, a, j, ha, hi, hp, hj, hq⟩ := generators hG hns
      let c : C := ⟨cls (FiniteGrp.of P), FiniteGrp.of P, two_card hG P, rfl⟩
      have he : cls (R c) = cls (FiniteGrp.of P) := (rep c).choose_spec.2
      obtain ⟨e⟩ := (cls_eq_iff (R c) (FiniteGrp.of P)).mp he
      exact ⟨c, modeled hG hns ha hi hp hj hq e⟩)
  have hC : Nat.card C ≤ 267 := (Nat.card_coe_set_eq _).le.trans g_sixty_four_le_267
  calc
    _ ≤ ∑ c : C, gWith (F c) 29120 := cover
    _ ≤ ∑ _c : C, 64 ^ 6 * inverterBound :=
      Finset.sum_le_sum fun c _ => model_bound (R c) (rep c).choose_spec.1
    _ = Nat.card C * (64 ^ 6 * inverterBound) := by simp [Nat.card_eq_fintype_card]
    _ ≤ 267 * (64 ^ 6 * inverterBound) := Nat.mul_le_mul_right _ hC
    _ ≤ 2 ^ 89 := by decide +kernel

end Erdos1160.Order29120

/-- info: 'Erdos1160.Order29120.gWith_order29120_simple_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order29120.gWith_order29120_simple_le

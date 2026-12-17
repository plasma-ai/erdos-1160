module

public import Erdos1160.Order10920SylowConstraints
import all Erdos1160.Order1040InvolutionIncidence
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order2464And3432Solvable

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.SeedFourteen.Order10920

private theorem conj_of_inverts_five {G : Type} [Group G] [Finite G] (P : Sylow 5 G)
    (hP : Nat.card P = 5) (hc : Nat.card (centralizer (P : Set G)) = 5)
    {x y : G} (hx : orderOf x = 2) (hy : orderOf y = 2)
    (hxN : x ∈ normalizer (P : Set G)) (hyN : y ∈ normalizer (P : Set G)) : IsConj x y := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : IsCyclic P := isCyclic_of_prime_card hP
  have he : P.toSubgroup = centralizer (P : Set G) := eq_of_le_of_card_ge (le_centralizer _) (hc.trans hP.symm).le
  have hinv {u : G} (hu : orderOf u = 2) (hn : u ∈ normalizer (P : Set G)) : InvertsSubgroup u P.toSubgroup := by
    apply (involution_centralizes_or_inverts_prime_subgroup P.toSubgroup hP (hu ▸ pow_orderOf_eq_one u) hn).resolve_left
    intro hh
    exact (by decide : ¬ 2 ∣ 5) (hu ▸ hc ▸ (centralizer (P : Set G)).orderOf_dvd_natCard hh)
  let w := y * x
  have hw : w ∈ P.toSubgroup := by
    rw [he]
    intro a ha
    symm
    apply mul_inv_eq_iff_eq_mul.mp
    calc
      w * a * w⁻¹ = y * (x * a * x⁻¹) * y⁻¹ := by dsimp [w]; group
      _ = y * a⁻¹ * y⁻¹ := by rw [hinv hx hxN a ha]
      _ = a := (hinv hy hyN _ (P.toSubgroup.inv_mem ha)).trans (inv_inv a)
  have hw5 : w ^ 5 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hP ▸ P.toSubgroup.orderOf_dvd_natCard hw)
  have hx2 : x * x = 1 := by simpa only [pow_two] using (hx ▸ pow_orderOf_eq_one x : x ^ 2 = 1)
  have hI := hinv hx hxN ((w ^ 3)⁻¹) (P.toSubgroup.inv_mem (P.toSubgroup.pow_mem hw 3))
  rw [inv_inv] at hI
  apply isConj_iff.mpr
  refine ⟨w ^ 3,?_⟩
  calc
    w ^ 3 * x * (w ^ 3)⁻¹ = w ^ 3 * (x * (w ^ 3)⁻¹ * x⁻¹) * x := by group
    _ = w ^ 6 * x := by rw [hI,← pow_add]
    _ = y := by rw [show 6 = 5 + 1 by decide, pow_add, hw5, one_mul, pow_one]; simp [w,mul_assoc,hx2]

theorem involution_fusion_of_centralizer_five (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 10920) (h5 : Nat.card (Sylow 5 G) = 546) (P : Sylow 5 G) (hP : Nat.card P = 5)
    (hc : Nat.card (centralizer (P : Set G)) = 5) {x y : G} (hx : orderOf x = 2) (hy : orderOf y = 2) :
    IsConj x y := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hex (u : G) (hu : orderOf u = 2) : ∃ g : G, MulAut.conj g u ∈ normalizer (P : Set G) := by
    have hsq : u ^ 2 = 1 := hu ▸ pow_orderOf_eq_one u
    have hm := simple_involution_card_fixedBy_modEq_four (X := Sylow 5 G) (hG ▸ (by decide)) hsq
    change Nat.card (fixedBy (Sylow 5 G) u) % 4 = Nat.card (Sylow 5 G) % 4 at hm
    rw [h5] at hm
    obtain ⟨⟨Q,hQ⟩⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (fixedBy (Sylow 5 G) u) by omega)).1
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G Q P
    exact ⟨g,hg ▸ ((order1040_normalizer_move g u Q).mp (Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp hQ)))⟩
  obtain ⟨a,ha⟩ := hex x hx
  obtain ⟨b,hb⟩ := hex y hy
  have hax : IsConj x (MulAut.conj a x) := isConj_iff.mpr ⟨a,rfl⟩
  have hby : IsConj y (MulAut.conj b y) := isConj_iff.mpr ⟨b,rfl⟩
  exact hax.trans ((conj_of_inverts_five P hP hc (((MulAut.conj a).orderOf_eq x).trans hx)
    (((MulAut.conj b).orderOf_eq y).trans hy) ha hb).trans hby.symm)

end Erdos1160.SeedFourteen.Order10920

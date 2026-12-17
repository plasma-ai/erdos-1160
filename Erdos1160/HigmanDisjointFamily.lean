module

public import Erdos1160.HigmanClassTwo
public import Erdos1160.HigmanCount
public import Erdos1160.PowerMonotone

/-!
# Higman groups outside the direct-product image

A factor of order two supplies a central involution outside the square
subgroup. In a spanning Higman group its first coordinate is nonzero,
its quadratic value vanishes, and adding it leaves the quadratic map
unchanged. Families without such directions therefore count separately
from the groups obtained by adjoining a direct factor of order two.
-/

@[expose] public section

open Finset CategoryTheory

namespace Erdos1160.Higman

private theorem c2_sq_eq_one (x : C2) : x ^ 2 = 1 := by
  rcases Cancellation.eq_one_or_eq_c x with rfl | rfl
  · exact one_pow _
  · rw [pow_two, Cancellation.c_mul_c]

/-- A direct factor of order two forces a nonzero direction that vanishes
under the quadratic map and leaves all its values unchanged. -/
theorem exists_bad_quadratic_direction_of_double {G : Type} [Group G] {d k : ℕ}
    {b : Idx d → Fin k → ZMod 2} (hb : Spans b) (e : G × C2 ≃* HG b) :
    ∃ v : Fin d → ZMod 2, v ≠ 0 ∧ quad b v = 0 ∧ ∀ w, quad b (v + w) = quad b w := by
  let c : G × C2 := (1, Cancellation.c)
  let x := e c
  have hsq : x ^ 2 = 1 := by
    change e c ^ 2 = 1
    rw [← map_pow, ← e.map_one]
    congr 1
    ext
    · exact one_pow _
    · exact c2_sq_eq_one _
  have hcomm (y : HG b) : Commute x y := by
    obtain ⟨z, rfl⟩ := e.surjective y
    have hc : Commute c z := by
      change c * z = z * c
      ext
      · change 1 * z.1 = z.1 * 1
        simp
      · change Cancellation.c * z.2 = z.2 * Cancellation.c
        exact mul_comm _ _
    exact hc.map e
  have hv : x.v ≠ 0 := by
    intro hv
    let f : HG b →* C2 := (MonoidHom.snd G C2).comp e.symm.toMonoidHom
    have hle : Subgroup.closure (Set.range fun y : HG b => y ^ 2) ≤ f.ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨y, rfl⟩
      change f (y ^ 2) = 1
      rw [map_pow, c2_sq_eq_one]
    have hfx : f x = 1 := hle ((mem_square_closure_HG_iff hb x).mpr hv)
    have hc : f x = Cancellation.c := by simp [f, c, x]
    exact Cancellation.c_ne_one (hc.symm.trans hfx)
  refine ⟨x.v, hv, ?_, ?_⟩
  · rw [← sq_w, hsq]
    rfl
  · intro w
    let y : HG b := ⟨w, 0⟩
    change quad b (x.v + y.v) = quad b y.v
    rw [← mul_v, ← sq_w, (hcomm y).mul_pow, hsq, one_mul, sq_w]

open Classical in
/-- Spanning families whose quadratic maps have no bad directions. -/
noncomputable def spanningWithoutBadQuadraticDirection (d k : ℕ) : Finset (Idx d → Fin k → ZMod 2) :=
  (spanning d k).filter fun b =>
    ¬ ∃ v : Fin d → ZMod 2, v ≠ 0 ∧ quad b v = 0 ∧ ∀ w, quad b (v + w) = quad b w

open Classical in
/-- The isomorphism classes of the spanning families without bad directions. -/
noncomputable def spanningWithoutBadClasses (d k : ℕ) :
    Finset (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  (spanningWithoutBadQuadraticDirection d k).image (hclass d k)

/-- The dyadic classes not obtained by taking a product with `C2`. -/
def outsideDoubleClasses (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  (cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ n}) \
    (doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ (n - 1)}))

theorem outsideDoubleClasses_finite (n : ℕ) : (outsideDoubleClasses n).Finite :=
  (classes_finite (2 ^ n)).sdiff

theorem ncard_outsideDoubleClasses (n : ℕ) (hn : 0 < n) :
    (outsideDoubleClasses n).ncard = g (2 ^ n) - g (2 ^ (n - 1)) := by
  let Q := cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ n}
  let P := cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ (n - 1)}
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hsub : doubleClass '' P ⊆ Q := by
    rintro z ⟨y, hy, rfl⟩
    simpa only [hpow] using doubleClass_mapsTo (2 ^ (n - 1)) hy
  change (Q \ (doubleClass '' P)).ncard = _
  rw [Set.ncard_sdiff' hsub (classes_finite _),
    (doubleClass_injOn (2 ^ (n - 1))).ncard_image]
  rfl

/-- A retained Higman class cannot be in the image of doubling. -/
theorem spanningWithoutBadClasses_subset (d k : ℕ) :
    (↑(spanningWithoutBadClasses d k) : Set _) ⊆ outsideDoubleClasses (d + k) := by
  classical
  intro z hz
  obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hz)
  obtain ⟨hspan, hgood⟩ := mem_filter.mp hb
  refine ⟨⟨FiniteGrp.of (HG b), card_HG b, rfl⟩, ?_⟩
  rintro ⟨_, ⟨G, -, rfl⟩, heq⟩
  rw [doubleClass_cls, hclass, cls_eq_iff] at heq
  exact hgood (exists_bad_quadratic_direction_of_double
    (by simpa [spanning] using hspan) heq.some)

/-- At most one orbit factor of the retained families can lie in each class. -/
theorem card_spanning_without_bad_le_mul_card_classes (d k : ℕ) :
    #(spanningWithoutBadQuadraticDirection d k) ≤ glCard d * glCard k *
      #(spanningWithoutBadClasses d k) := by
  classical
  refine card_le_mul_card_image (f := hclass d k) _ _ fun a ha => ?_
  obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
  apply (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
  exact card_fiber_le d k b (mem_filter.mp hb).1

/-- At most one orbit factor of the retained families can lie in each class
outside the image of direct products. -/
theorem card_spanning_without_bad_le (d k : ℕ) (hpos : 0 < d + k) :
    #(spanningWithoutBadQuadraticDirection d k) ≤ glCard d * glCard k *
      (g (2 ^ (d + k)) - g (2 ^ (d + k - 1))) := by
  refine (card_spanning_without_bad_le_mul_card_classes d k).trans (Nat.mul_le_mul_left _ ?_)
  rw [← ncard_outsideDoubleClasses (d + k) hpos, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (spanningWithoutBadClasses_subset d k) (outsideDoubleClasses_finite _)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_spanning_without_bad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_spanning_without_bad_le

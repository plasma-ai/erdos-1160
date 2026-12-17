module

public import Erdos1160.ElementaryEightActionSize
public import Erdos1160.Order1536RankFiveFrattiniRotation
import Erdos1160.QuaternionFrattiniImage
import Erdos1160.SelfCentralizingOddHall
import all Erdos1160.ElementaryEightPairActions

/-!
# Cubic actions on a Frattini subgroup of order eight

An order-three action on the Frattini subgroup forces the elementary
abelian model. A conjugation image of order two would commute with the
rotation, which the elementary automorphism group excludes.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private theorem involutive_columns_commuting_with_rotation :
    ∀ c : Cols, columnProduct c c = identityColumns →
      columnProduct c rotationColumns = columnProduct rotationColumns c → c = identityColumns := by
  decide +kernel

private theorem elementary_eight_cubic_commuting_involution_eq_one
    (a b : MulAut ElementaryKernelEight) (ha : a ^ 3 = 1) (hne : a ≠ 1) (hb : b ^ 2 = 1)
    (hc : Commute b a) : b = 1 := by
  let e := MulAut.congr tupleCoordinates.toMultiplicative
  have hea : e a ^ 3 = 1 := by rw [← map_pow, ha, map_one]
  have hne' : e a ≠ 1 := fun h => hne (e.injective (h.trans (map_one e).symm))
  obtain ⟨d, hd⟩ := (normalize_rotation (e a) hea).resolve_left hne'
  let f := (MulAut.conj d).toMonoidHom.comp e.toMonoidHom
  let c := f b
  have hs : c ^ 2 = 1 := by
    change f b ^ 2 = 1
    rw [← map_pow, hb, map_one]
  have hcomm := (hc.map f).eq
  change c * MulAut.conj d (e a) = MulAut.conj d (e a) * c at hcomm
  rw [hd] at hcomm
  have hcols := congrArg columns hcomm
  simp only [columns_mul, fixedRotation, columns_columnsAut] at hcols
  have heq := involutive_columns_commuting_with_rotation _ (columns_square c hs) hcols
  have hone : f b = f 1 := by
    rw [map_one]
    exact columns_injective (heq.trans columns_one.symm)
  exact e.injective ((MulAut.conj d).injective hone)

private theorem frattini_elementary_eight_of_cubic_restriction
    {G : Type} [Group G] [Finite G] (hp : IsPGroup 2 G) (hF : Nat.card (frattini G) = 8)
    (a : MulAut G) (ha : a ^ 3 = 1) (hna : MulAut.characteristic (frattini G) a ≠ 1) :
    Nonempty (frattini G ≃* ElementaryKernelEight) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let b := MulAut.characteristic (frattini G) a
  have hb : b ^ 3 = 1 := by rw [← map_pow, ha, map_one]
  have hb3 : orderOf b = 3 := orderOf_eq_prime hb hna
  have hthree : 3 ∣ Nat.card (MulAut (frattini G)) := hb3 ▸ orderOf_dvd_natCard b
  have transport {T : Type} [Group T] (e : frattini G ≃* T) : 3 ∣ Nat.card (MulAut T) :=
    Nat.card_congr (MulAut.congr e).toEquiv ▸ hthree
  rcases order_eight_models (frattini G) hF with h | h | h | h | h
  · obtain ⟨e⟩ := h
    exact (three_not_dvd_card_mulAut_cyclic_eight (transport e)).elim
  · obtain ⟨e⟩ := h
    exact (three_not_dvd_card_mulAut_cyclic_four_times_two (transport e)).elim
  · exact h
  · obtain ⟨e⟩ := h
    exact (three_not_dvd_card_mulAut_dihedral_four (transport e)).elim
  · obtain ⟨e⟩ := h
    exact (frattini_not_quaternion_of_three_dvd_mulAut hp hthree ⟨e.symm⟩).elim

/-- A two-group acting by conjugation on an elementary Frattini subgroup
of order eight has an image of order one, two or four. A nontrivial cubic
Frattini action excludes order two. -/
theorem elementary_frattini_eight_centralizer_index_cases
    {G : Type*} [Group G] [Finite G] (hp : IsPGroup 2 G)
    (e : frattini G ≃* ElementaryKernelEight) :
    let C := centralizer (frattini G : Set G)
    (C.index = 1 ∨ C.index = 2 ∨ C.index = 4) ∧
      ∀ a : MulAut G, a ^ 3 = 1 → MulAut.characteristic (frattini G) a ≠ 1 → C.index ≠ 2 := by
  let F := frattini G
  let g := MulAut.conjNormal (H := F)
  let f := (MulAut.congr e).toMonoidHom.comp g
  have hker : f.ker = centralizer (F : Set G) := by
    rw [show f = (MulAut.congr e).toMonoidHom.comp g from rfl,
      MonoidHom.ker_comp_of_injective _ _ (MulAut.congr e).injective, conjNormal_ker_eq_centralizer]
  have hindex : (centralizer (F : Set G)).index = Nat.card f.range := by
    rw [← hker, Subgroup.index_ker]
  have hsq (x : f.range) : x ^ 2 = 1 := by
    obtain ⟨y, rfl⟩ := f.rangeRestrict_surjective x
    rw [← map_pow]
    apply Subtype.ext
    change f (y ^ 2) = 1
    apply MonoidHom.mem_ker.mp
    rw [hker]
    apply Subgroup.mem_centralizer_iff.mpr
    intro z hz
    have hy : y ^ 2 ∈ F := by
      rw [show F = frattini G from rfl, ← exponentTwoLayer_top_eq_frattini hp]
      exact square_mem_exponentTwoLayer (Subgroup.mem_top y)
    exact congrArg Subtype.val (e.injective (by rw [map_mul, map_mul, mul_comm] :
      e (⟨z, hz⟩ * ⟨y ^ 2, hy⟩) = e (⟨y ^ 2, hy⟩ * ⟨z, hz⟩)))
  have hle := elementary_eight_square_one_subgroup_card_le f.range hsq
  have hcard := IsPGroup.of_exponent_dvd_pow (p := 2) (n := 1)
    (Monoid.exponent_dvd_of_forall_pow_eq_one hsq)
  obtain ⟨j, hj⟩ := hcard.exists_card_eq
  have hj' : j ≤ 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hj ▸ hle)
  change _ ∧ ∀ a : MulAut G, a ^ 3 = 1 → MulAut.characteristic F a ≠ 1 →
    (centralizer (F : Set G)).index ≠ 2
  rw [hindex]
  constructor
  · rw [hj]
    interval_cases j <;> decide
  · intro a ha hna htwo
    let A := MulAut.characteristic F a
    let B := MulAut.congr e A
    have hB : B ^ 3 = 1 := by
      change (MulAut.congr e (MulAut.characteristic F a)) ^ 3 = 1
      rw [← map_pow, ← map_pow, ha, map_one, map_one]
    have hBn : B ≠ 1 := fun h => hna ((MulAut.congr e).injective (h.trans (map_one _).symm))
    have hcompat (x : G) : B * f x = f (a x) * B := by
      change MulAut.congr e A * MulAut.congr e (g x) =
        MulAut.congr e (g (a x)) * MulAut.congr e A
      rw [← map_mul, ← map_mul]
      congr 1
      apply MulEquiv.ext
      intro z
      apply Subtype.ext
      change a (x * (z : G) * x⁻¹) = a x * a (z : G) * (a x)⁻¹
      simp only [map_mul, map_inv]
    obtain ⟨b, hbn, huniq⟩ := (Nat.card_eq_two_iff' (1 : f.range)).mp htwo
    obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp b.property
    have hbx : f (a x) ≠ 1 := by
      intro he
      have h := hcompat x
      rw [he, one_mul, ← mul_one B] at h
      exact hbn (Subtype.ext (hx.symm.trans (mul_left_cancel h)))
    have hb' : (⟨f (a x), ⟨a x, rfl⟩⟩ : f.range) = b :=
      huniq _ fun h => hbx (congrArg Subtype.val h)
    have hc : Commute b.val B := by
      have h := hcompat x
      rw [hx, show f (a x) = b.val from congrArg Subtype.val hb'] at h
      exact h.symm
    exact hbn (Subtype.ext (elementary_eight_cubic_commuting_involution_eq_one B b.val hB hBn
      (congrArg Subtype.val (hsq b)) hc))

/-- A nontrivial cubic action on an order-eight Frattini subgroup forces
the elementary model with either central Frattini subgroup or centralizer
of index four. The group order and generator rank can be supplied separately. -/
theorem frattini_eight_cubic_action_cases
    {G : Type} [Group G] [Finite G] (hp : IsPGroup 2 G) (hF : Nat.card (frattini G) = 8)
    (a : MulAut G) (ha : a ^ 3 = 1) (hna : MulAut.characteristic (frattini G) a ≠ 1) :
    Nonempty (frattini G ≃* ElementaryKernelEight) ∧
      (frattini G ≤ center G ∨ (centralizer (frattini G : Set G)).index = 4) := by
  obtain ⟨e⟩ := frattini_elementary_eight_of_cubic_restriction hp hF a ha hna
  obtain ⟨hc, hn⟩ := elementary_frattini_eight_centralizer_index_cases hp e
  refine ⟨⟨e⟩, ?_⟩
  rcases hc with hc | hc | hc
  · left
    have ht := Subgroup.index_eq_one.mp hc
    intro z hz
    apply Subgroup.mem_center_iff.mpr
    intro x
    have hx : x ∈ centralizer (frattini G : Set G) := ht.symm ▸ Subgroup.mem_top x
    exact (Subgroup.mem_centralizer_iff.mp hx z hz).symm
  · exact (hn a ha hna hc).elim
  · exact Or.inr hc

end Erdos1160

/-- info: 'Erdos1160.elementary_frattini_eight_centralizer_index_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementary_frattini_eight_centralizer_index_cases

/-- info: 'Erdos1160.frattini_eight_cubic_action_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_eight_cubic_action_cases

module

public import Erdos1160.BinaryFrattiniFixedTernaryAction
import all Erdos1160.BinaryFrattiniFixedTernaryAction
import all Erdos1160.FrattiniCoordinates
import all Erdos1160.FrattiniSquareParent
import Mathlib.Tactic.Group

/-! # The Frattini subgroup of a ternary displacement subgroup -/

@[expose] public section

namespace Erdos1160

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

private theorem displacementSubgroup_normal (a : MulAut G) :
    (displacementSubgroup a).Normal := by
  constructor
  intro x hx g
  refine closure_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, rfl⟩
    have hl : (y * g⁻¹)⁻¹ * a (y * g⁻¹) ∈ displacementSubgroup a :=
      subset_closure ⟨y * g⁻¹, rfl⟩
    have hr : (g⁻¹)⁻¹ * a (g⁻¹) ∈ displacementSubgroup a := subset_closure ⟨g⁻¹, rfl⟩
    convert (displacementSubgroup a).mul_mem hl ((displacementSubgroup a).inv_mem hr) using 1
    simp only [map_mul, map_inv]
    group
  · simpa only [mul_one, mul_inv_cancel] using (displacementSubgroup a).one_mem
  · intro y z _ _ hy hz
    convert (displacementSubgroup a).mul_mem hy hz using 1
    group
  · intro y _ hy
    convert (displacementSubgroup a).inv_mem hy using 1
    group

/-- The automorphism maps its displacement subgroup to itself. -/
theorem displacementSubgroup_map_eq (a : MulAut G) :
    (displacementSubgroup a).map a.toMonoidHom = displacementSubgroup a := by
  rw [displacementSubgroup, MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨a x, by simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ⟨a.symm x, rfl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, MulEquiv.apply_symm_apply]

/-- The ambient automorphism restricts to its displacement subgroup. -/
def displacementSubgroupAction (a : MulAut G) : MulAut (displacementSubgroup a) :=
  (a.subgroupMap (displacementSubgroup a)).trans (MulEquiv.subgroupCongr (displacementSubgroup_map_eq a))

@[simp]
theorem coe_displacementSubgroupAction_apply (a : MulAut G) (x : displacementSubgroup a) :
    (displacementSubgroupAction a x : G) = a x := rfl

/-- A ternary automorphism remains ternary on its displacement subgroup. -/
theorem displacementSubgroupAction_cube (a : MulAut G) (ha3 : a ^ 3 = 1) :
    displacementSubgroupAction a ^ 3 = 1 := by
  ext x
  simpa only [pow_succ', pow_zero, mul_one, MulAut.mul_apply, MulAut.one_apply,
    coe_displacementSubgroupAction_apply] using apply_ternary_three a ha3 (x : G)

/-- Each displacement is already the displacement of an element in the displacement
subgroup when the Frattini subgroup is fixed pointwise. -/
theorem displacementSubgroupAction_displacementSubgroup_eq_top [Finite G] (hG : IsPGroup 2 G)
    (a : MulAut G) (ha3 : a ^ 3 = 1) (ha : ∀ x ∈ frattini G, a x = x) :
    displacementSubgroup (displacementSubgroupAction a) = ⊤ := by
  let : (displacementSubgroup a).Normal := displacementSubgroup_normal a
  have hfactor (x : G) : ∃ m : displacementSubgroup a, x⁻¹ * a x = (m : G)⁻¹ * a m := by
    have hx : x ∈ a.toMonoidHom.eqLocus (MonoidHom.id G) ⊔ displacementSubgroup a := by
      rw [fixed_sup_displacementSubgroup_eq_top hG a ha3 ha]
      exact mem_top x
    obtain ⟨f, hf, m, hm, rfl⟩ := mem_sup_of_normal_right.mp hx
    change a f = f at hf
    refine ⟨⟨m, hm⟩, ?_⟩
    simp only [map_mul, hf, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  apply eq_top_iff.mpr
  intro m _
  suffices h : (m : G) ∈ (displacementSubgroup (displacementSubgroupAction a)).map
      (displacementSubgroup a).subtype by
    obtain ⟨y, hy, he⟩ := h
    exact (Subtype.ext he : y = m) ▸ hy
  refine (closure_le _).mpr ?_ m.property
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hfactor x
  exact ⟨y⁻¹ * displacementSubgroupAction a y, subset_closure ⟨y, rfl⟩, hy.symm⟩

/-- If displacements of a ternary automorphism generate a finite 2-group, its fixed
elements lie in the Frattini subgroup. -/
theorem fixed_le_frattini_of_displacementSubgroup_eq_top [Finite G] (hG : IsPGroup 2 G)
    (a : MulAut G) (ha3 : a ^ 3 = 1) (hD : displacementSubgroup a = ⊤) :
    a.toMonoidHom.eqLocus (MonoidHom.id G) ≤ frattini G := by
  obtain ⟨e⟩ := frattini_binary_coordinates hG
  let f := e.toMonoidHom.comp (QuotientGroup.mk' (frattini G))
  let n := f * f.comp a.toMonoidHom * (f.comp a.toMonoidHom).comp a.toMonoidHom
  have hn (x : G) : n x = f (x * a x * a (a x)) := by
    simp only [n, MonoidHom.mul_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul]
  have hker : displacementSubgroup a ≤ n.ker := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨x, rfl⟩
    change n (x⁻¹ * a x) = 1
    rw [hn, displacement_orbit_product_eq_one a ha3 x, map_one]
  intro x hx
  change a x = x at hx
  have hnx := hker (hD ▸ mem_top x)
  simp only [MonoidHom.mem_ker, hn, hx] at hnx
  have hs : f (x * x) = 1 := by
    change e ((x * x : G) : G ⧸ frattini G) = 1
    rw [← pow_two, (QuotientGroup.eq_one_iff _).mpr (sq_mem_frattini_of_isPGroup_two hG x), map_one]
  have hfx : f x = 1 := by
    rwa [map_mul, hs, one_mul] at hnx
  apply (QuotientGroup.eq_one_iff _).mp
  exact e.injective (hfx.trans (map_one e).symm)

private theorem frattini_le_ambient_frattini [Finite G] (hG : IsPGroup 2 G)
    (D : Subgroup G) : frattini D ≤ (frattini G).subgroupOf D := by
  rw [frattini_eq_square_closure (hG.to_subgroup D)]
  apply (closure_le _).mpr
  rintro _ ⟨x, rfl⟩
  exact sq_mem_frattini_of_isPGroup_two hG (x : G)

/-- The elements of a ternary displacement subgroup fixed by the ambient automorphism
are exactly its intrinsic Frattini subgroup. -/
theorem displacementSubgroup_fixed_eq_frattini [Finite G] (hG : IsPGroup 2 G)
    (a : MulAut G) (ha3 : a ^ 3 = 1) (ha : ∀ x ∈ frattini G, a x = x) :
    (a.toMonoidHom.eqLocus (MonoidHom.id G)).subgroupOf (displacementSubgroup a) =
      frattini (displacementSubgroup a) := by
  let D := displacementSubgroup a
  let b := displacementSubgroupAction a
  have hD := hG.to_subgroup D
  have hfix := fixed_le_frattini_of_displacementSubgroup_eq_top hD b
    (displacementSubgroupAction_cube a ha3)
    (displacementSubgroupAction_displacementSubgroup_eq_top hG a ha3 ha)
  refine le_antisymm (fun x hx => hfix (Subtype.ext hx : b x = x)) ?_
  exact fun x hx => ha x (frattini_le_ambient_frattini hG D hx)

/-- The intersection of the ambient Frattini subgroup with the displacement subgroup
is the intrinsic Frattini subgroup. -/
theorem displacementSubgroup_ambient_frattini_eq_frattini [Finite G] (hG : IsPGroup 2 G)
    (a : MulAut G) (ha3 : a ^ 3 = 1) (ha : ∀ x ∈ frattini G, a x = x) :
    (frattini G).subgroupOf (displacementSubgroup a) = frattini (displacementSubgroup a) := by
  refine le_antisymm ?_ (frattini_le_ambient_frattini hG _)
  rw [← displacementSubgroup_fixed_eq_frattini hG a ha3 ha]
  exact fun x hx => ha x hx

/-- The intrinsic Frattini subgroup of the displacement subgroup is central. -/
theorem displacementSubgroup_frattini_le_center [Finite G] (hG : IsPGroup 2 G)
    (a : MulAut G) (ha : ∀ x ∈ frattini G, a x = x) :
    frattini (displacementSubgroup a) ≤ center (displacementSubgroup a) := by
  intro x hx
  apply mem_center_iff.mpr
  intro y
  apply Subtype.ext
  exact mem_centralizer_iff.mp
    (displacementSubgroup_le_centralizer a (frattini G) ha y.property) x
    (frattini_le_ambient_frattini hG (displacementSubgroup a) hx) |>.symm

private theorem fourthPower_mul_of_central_frattini [Finite G] (hG : IsPGroup 2 G)
    (hC : frattini G ≤ center G) (x y : G) : (x * y) ^ 4 = x ^ 4 * y ^ 4 := by
  let c := ⁅y, x⁆
  have hc (z : G) : Commute z c :=
    mem_center_iff.mp (hC (commutator_mem_frattini hG y x)) z
  have hy (z : G) : Commute z (y ^ 2) :=
    mem_center_iff.mp (hC (sq_mem_frattini_of_isPGroup_two hG y)) z
  have hc2 : c ^ 2 = 1 := by
    rw [(hc y).commutatorElement_pow_left]
    exact (hy x).symm.commutator_eq
  have hsq : (x * y) ^ 2 = c * (x ^ 2 * y ^ 2) := by
    calc
      (x * y) ^ 2 = x * (c * (x * y)) * y := by
        simp only [c, commutatorElement_def, pow_two]
        group
      _ = c * (x ^ 2 * y ^ 2) := by
        rw [← mul_assoc x c, (hc x).eq]
        simp only [pow_two]
        group
  calc
    (x * y) ^ 4 = ((x * y) ^ 2) ^ 2 := by rw [← pow_mul]
    _ = (c * (x ^ 2 * y ^ 2)) ^ 2 := by rw [hsq]
    _ = c ^ 2 * (x ^ 2 * y ^ 2) ^ 2 := ((hc _).symm.mul_pow 2)
    _ = x ^ 4 * y ^ 4 := by rw [hc2, one_mul, (hy (x ^ 2)).mul_pow, ← pow_mul, ← pow_mul]

/-- Every element of a ternary displacement subgroup has fourth power one. -/
theorem displacementSubgroup_pow_four_eq_one [Finite G] (hG : IsPGroup 2 G)
    (a : MulAut G) (ha3 : a ^ 3 = 1) (ha : ∀ x ∈ frattini G, a x = x)
    (x : displacementSubgroup a) : x ^ 4 = 1 := by
  let D := displacementSubgroup a
  let b := displacementSubgroupAction a
  have hD := hG.to_subgroup D
  let f : D →* D :=
    { toFun := fun u => u ^ 4
      map_one' := one_pow _
      map_mul' := fourthPower_mul_of_central_frattini hD
        (displacementSubgroup_frattini_le_center hG a ha) }
  have hf : displacementSubgroup b ≤ f.ker := by
    apply (closure_le _).mpr
    rintro _ ⟨y, rfl⟩
    let u := y⁻¹ * b y
    have hu : b (u ^ 2) = u ^ 2 := by
      apply Subtype.ext
      exact ha _ (sq_mem_frattini_of_isPGroup_two hG (u : G))
    have hfu : f (b u) = f u := by
      change (b u) ^ (2 * 2) = u ^ (2 * 2)
      rw [pow_mul, pow_mul, ← map_pow, hu]
    have hfb (v : D) : f (b v) = b (f v) := (map_pow b v 4).symm
    have hfu₂ : f (b (b u)) = f u := by rw [hfb, hfu, ← hfb, hfu]
    have hprod : u * b u * b (b u) = 1 :=
      displacement_orbit_product_eq_one b (displacementSubgroupAction_cube a ha3) y
    have he : (f u) ^ 3 = 1 := by
      have h := congrArg f hprod
      simpa only [map_mul, map_one, hfu₂, hfu, pow_succ, pow_zero, one_mul] using h
    exact eq_one_of_binary_cube_eq_one hD _ he
  exact hf ((displacementSubgroupAction_displacementSubgroup_eq_top hG a ha3 ha).symm ▸ mem_top x)

/-- The Frattini subgroup of a ternary displacement subgroup is elementary abelian. -/
theorem displacementSubgroup_frattini_binary_coordinates [Finite G] (hG : IsPGroup 2 G)
    (a : MulAut G) (ha3 : a ^ 3 = 1) (ha : ∀ x ∈ frattini G, a x = x) :
    ∃ d : ℕ, Nonempty
      (frattini (displacementSubgroup a) ≃* Multiplicative (Fin d → ZMod 2)) := by
  let D := displacementSubgroup a
  have hC := displacementSubgroup_frattini_le_center hG a ha
  let f : frattini D →* D :=
    { toFun := fun u => (u : D) ^ 2
      map_one' := one_pow _
      map_mul' := fun u v => (show Commute (u : D) (v : D) from
        mem_center_iff.mp (hC v.property) u).mul_pow 2 }
  apply Higman.finite_mulEquiv_binary_of_sq_eq_one
  intro u
  apply Subtype.ext
  suffices h : (u : D) ∈ f.ker.map (frattini D).subtype by
    obtain ⟨v, hv, he⟩ := h
    exact (Subtype.ext he : v = u) ▸ hv
  refine ((frattini_eq_square_closure (hG.to_subgroup D)).le.trans ((closure_le _).mpr ?_)) u.property
  rintro _ ⟨x, rfl⟩
  let v : frattini D := ⟨x ^ 2, sq_mem_frattini_of_isPGroup_two (hG.to_subgroup D) x⟩
  refine ⟨v, ?_, rfl⟩
  change (x ^ 2) ^ 2 = 1
  rw [← pow_mul]
  exact displacementSubgroup_pow_four_eq_one hG a ha3 ha x

end Erdos1160

/-- info: 'Erdos1160.displacementSubgroupAction_displacementSubgroup_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.displacementSubgroupAction_displacementSubgroup_eq_top

/-- info: 'Erdos1160.displacementSubgroup_fixed_eq_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.displacementSubgroup_fixed_eq_frattini

/-- info: 'Erdos1160.displacementSubgroup_ambient_frattini_eq_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.displacementSubgroup_ambient_frattini_eq_frattini

/-- info: 'Erdos1160.displacementSubgroup_pow_four_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.displacementSubgroup_pow_four_eq_one

/-- info: 'Erdos1160.displacementSubgroup_frattini_binary_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.displacementSubgroup_frattini_binary_coordinates

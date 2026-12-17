module

public import Erdos1160.FixedFreeDihedralActions
public import Erdos1160.FrattiniCoordinates
public import Erdos1160.OrderFourAndSix

import all Erdos1160.FixedFreeDihedralActions

/-!
# Marking the Frattini subgroup under a fixed-free dihedral action

For a rank-four group of order 256, the fixed subgroup of a reflection
in the abelian Frattini subgroup has order four. Its two possible
isomorphism types yield two common markings of the fixed-free action.
-/

@[expose] public section

namespace Erdos1160

/-- Restrict an automorphism to the characteristic Frattini subgroup. -/
def frattiniSubgroupAut (K : Type*) [Group K] : MulAut K →* MulAut (frattini K) where
  toFun a := (a.subgroupMap (frattini K)).trans
    (MulEquiv.subgroupCongr (Subgroup.characteristic_iff_map_eq.mp inferInstance a))
  map_one' := MulEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := MulEquiv.ext fun _ => Subtype.ext rfl

@[simp]
theorem frattiniSubgroupAut_apply_coe {K : Type*} [Group K] (a : MulAut K)
    (x : frattini K) : (frattiniSubgroupAut K a x : K) = a (x : K) :=
  rfl

/-- The cyclic and elementary models for an order-four reflection fixed subgroup. -/
abbrev RankFourFrattiniFixed (b : Bool) : Type :=
  if b then Multiplicative (ZMod 2 × ZMod 2) else Multiplicative (ZMod 4)

instance (b : Bool) : CommGroup (RankFourFrattiniFixed b) := by
  cases b
  · exact inferInstanceAs (CommGroup (Multiplicative (ZMod 4)))
  · exact inferInstanceAs (CommGroup (Multiplicative (ZMod 2 × ZMod 2)))

instance (b : Bool) : Finite (RankFourFrattiniFixed b) := by
  cases b
  · exact inferInstanceAs (Finite (ZMod 4))
  · exact inferInstanceAs (Finite (ZMod 2 × ZMod 2))

theorem card_rankFourFrattiniFixed (b : Bool) : Nat.card (RankFourFrattiniFixed b) = 4 := by
  cases b
  · exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 4)
  · calc
      _ = Nat.card (ZMod 2 × ZMod 2) := Nat.card_congr Multiplicative.toAdd
      _ = 4 := by rw [Nat.card_prod, Nat.card_zmod]

/-- Coordinates for the Frattini subgroup from two copies of its reflection fixed subgroup. -/
abbrev RankFourFrattiniModel (b : Bool) : Type :=
  RankFourFrattiniFixed b × RankFourFrattiniFixed b

theorem card_rankFourFrattiniModel (b : Bool) : Nat.card (RankFourFrattiniModel b) = 16 := by
  rw [Nat.card_prod, card_rankFourFrattiniFixed]

/-- The common rotation formula on the marked Frattini subgroup. -/
def rankFourFrattiniRotation (b : Bool) : MulAut (RankFourFrattiniModel b) where
  toFun v := (v.2⁻¹, v.1 * v.2⁻¹)
  invFun v := (v.2 * v.1⁻¹, v.1⁻¹)
  left_inv v := by cases v; simp
  right_inv v := by cases v; simp
  map_mul' x y := by
    rcases x with ⟨a, b₀⟩
    rcases y with ⟨c, d⟩
    exact Prod.ext (by change (b₀ * d)⁻¹ = b₀⁻¹ * d⁻¹; rw [mul_inv_rev, mul_comm])
      (by change (a * c) * (b₀ * d)⁻¹ = (a * b₀⁻¹) * (c * d⁻¹)
          rw [mul_inv_rev]
          ac_rfl)

/-- The common reflection formula on the marked Frattini subgroup. -/
def rankFourFrattiniReflection {b : Bool} (v : RankFourFrattiniModel b) :
    RankFourFrattiniModel b :=
  (v.1 * v.2⁻¹, v.2⁻¹)

/-- There are four possible kernel corrections for a reflection-fixed lift. -/
theorem card_rankFourFrattiniReflection_inverted (b : Bool) :
    Nat.card {v : RankFourFrattiniModel b // rankFourFrattiniReflection v = v⁻¹} = 4 := by
  let e : {v : RankFourFrattiniModel b // rankFourFrattiniReflection v = v⁻¹} ≃
      RankFourFrattiniFixed b :=
    { toFun := fun v => v.val.1
      invFun := fun a => ⟨(a, a ^ 2), Prod.ext (by
        change a * (a ^ 2)⁻¹ = a⁻¹
        rw [pow_two, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]) rfl⟩
      left_inv := fun v => by
        apply Subtype.ext
        have h : v.val.1 * v.val.2⁻¹ = v.val.1⁻¹ :=
          congrArg Prod.fst v.property
        change (v.val.1, v.val.1 ^ 2) = v.val
        apply Prod.ext
        · rfl
        · simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, pow_two] using
            (congrArg (fun x => x⁻¹ * v.val.1) h).symm
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (card_rankFourFrattiniFixed b)

/-- A rank-four Frattini subgroup with fixed-free dihedral rotation is
equivariantly isomorphic to one of two marked groups of order sixteen. -/
theorem exists_rank_four_frattini_dihedral_marking {K : Type} [Group K] [Finite K]
    (hK : Nat.card K = 256) (hrank : Group.rank K = 4)
    (ψ : DihedralGroup 3 →* MulAut K) (hf : ∀ x : K, ψ (.r 1) x = x → x = 1) :
    ∃ (b : Bool) (e : RankFourFrattiniModel b ≃* frattini K),
      (∀ x, e (rankFourFrattiniRotation b x) = frattiniSubgroupAut K (ψ (.r 1)) (e x)) ∧
      ∀ x, e (rankFourFrattiniReflection x) = frattiniSubgroupAut K (ψ (.sr 0)) (e x) := by
  have hp : IsPGroup 2 K := IsPGroup.of_card (n := 8) hK
  have hΦ := (frattini K).card_eq_card_quotient_mul_card_subgroup
  rw [hK, card_frattini_quotient_two_pow_rank hp, hrank] at hΦ
  have hΦcard : Nat.card (frattini K) = 16 := by omega
  let χ := (frattiniSubgroupAut K).comp ψ
  have hχ : ∀ x : frattini K, χ (.r 1) x = x → x = 1 := by
    intro x hx
    exact Subtype.ext (hf x (congrArg Subtype.val hx))
  have hc : χ (.r 1) ^ 3 = 1 := by
    rw [← map_pow, show DihedralGroup.r (1 : ZMod 3) ^ 3 = 1 by decide, map_one]
  let : CommGroup (frattini K) :=
    { (inferInstance : Group (frattini K)) with
      mul_comm := (isMulCommutative_of_order_sixteen_fixed_free_cube hΦcard _ hc hχ).is_comm.comm }
  let F := involutionFixedSubgroup (χ (.sr 0))
  have hF : Nat.card F = 4 := card_reflection_fixed_of_order_sixteen hΦcard χ hχ
  have hmodel : ∃ b : Bool, Nonempty (RankFourFrattiniFixed b ≃* F) := by
    rcases order_four_models F hF with ⟨⟨v⟩⟩ | ⟨⟨v⟩⟩
    · exact ⟨false, ⟨v.symm⟩⟩
    · exact ⟨true, ⟨v.symm⟩⟩
  obtain ⟨b, ⟨v⟩⟩ := hmodel
  let c := fixedFreeDihedralCoordinates χ hχ
  let e := (v.prodCongr v).trans c
  refine ⟨b, e, ?_, ?_⟩
  · intro x
    change c (v (x.2⁻¹), v (x.1 * x.2⁻¹)) = χ (.r 1) (c (v x.1, v x.2))
    rw [coordinates_rotation, map_mul, map_inv]
  · intro x
    change c (v (x.1 * x.2⁻¹), v (x.2⁻¹)) = χ (.sr 0) (c (v x.1, v x.2))
    rw [coordinates_reflection, map_mul, map_inv]


private theorem rankFourFrattiniFixed_generators (b : Bool) :
    ∃ w : Fin 2 → RankFourFrattiniFixed b, Subgroup.closure (Set.range w) = ⊤ := by
  cases b
  · obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Multiplicative (ZMod 4))
    let w : Fin 2 → RankFourFrattiniFixed false := fun _ => u
    refine ⟨w, top_unique ?_⟩
    intro x _
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hu x)
    exact (Subgroup.closure (Set.range w)).zpow_mem
      (Subgroup.subset_closure ⟨0, rfl⟩) k
  · let u : RankFourFrattiniFixed true := Multiplicative.ofAdd (1, 0)
    let v : RankFourFrattiniFixed true := Multiplicative.ofAdd (0, 1)
    let w : Fin 2 → RankFourFrattiniFixed true := fun i => if i = 0 then u else v
    refine ⟨w, top_unique ?_⟩
    intro x _
    have hcoordinates (x : RankFourFrattiniFixed true) : ∃ i j : Fin 2,
        x = u ^ i.val * v ^ j.val := by
      change Multiplicative (ZMod 2 × ZMod 2) at x
      refine ⟨⟨x.toAdd.1.val, ZMod.val_lt _⟩, ⟨x.toAdd.2.val, ZMod.val_lt _⟩, ?_⟩
      apply Multiplicative.toAdd.injective
      change x.toAdd = x.toAdd.1.val • ((1, 0) : ZMod 2 × ZMod 2) +
        x.toAdd.2.val • ((0, 1) : ZMod 2 × ZMod 2)
      apply Prod.ext <;> simp [nsmul_eq_mul]
    obtain ⟨i, j, rfl⟩ := hcoordinates x
    have hu : u ∈ Subgroup.closure (Set.range w) :=
      Subgroup.subset_closure ⟨0, by simp [w]⟩
    have hv : v ∈ Subgroup.closure (Set.range w) :=
      Subgroup.subset_closure ⟨1, by simp [w]⟩
    exact (Subgroup.closure (Set.range w)).mul_mem
      ((Subgroup.closure (Set.range w)).pow_mem hu i.val)
      ((Subgroup.closure (Set.range w)).pow_mem hv j.val)

/-- Two elements of the first factor, together with their rotations,
generate the marked Frattini subgroup. -/
theorem exists_rank_four_frattini_orbit_generators (b : Bool) :
    ∃ z : Fin 2 → RankFourFrattiniModel b,
      Subgroup.closure (Set.range z ∪ Set.range (rankFourFrattiniRotation b ∘ z)) = ⊤ := by
  obtain ⟨w, hw⟩ := rankFourFrattiniFixed_generators b
  let A := RankFourFrattiniFixed b
  let l : A →* A × A := MonoidHom.inl A A
  let r : A →* A × A := MonoidHom.inr A A
  let z := l ∘ w
  have hz : rankFourFrattiniRotation b ∘ z = r ∘ w := by
    funext i
    change ((1 : A)⁻¹, w i * (1 : A)⁻¹) = (1, w i)
    simp
  refine ⟨z, top_unique ?_⟩
  rw [hz]
  let H := Subgroup.closure (Set.range z ∪ Set.range (r ∘ w))
  have hl : (Subgroup.closure (Set.range w)).map l ≤ H := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact Subgroup.closure_mono Set.subset_union_left
  have hr : (Subgroup.closure (Set.range w)).map r ≤ H := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact Subgroup.closure_mono Set.subset_union_right
  rintro ⟨x, y⟩ _
  have hx : x ∈ Subgroup.closure (Set.range w) := hw ▸ Subgroup.mem_top x
  have hy : y ∈ Subgroup.closure (Set.range w) := hw ▸ Subgroup.mem_top y
  have hm := H.mul_mem (hl (Subgroup.mem_map_of_mem l hx)) (hr (Subgroup.mem_map_of_mem r hy))
  simpa only [l, r, MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul] using hm

end Erdos1160

/-- info: 'Erdos1160.exists_rank_four_frattini_dihedral_marking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_rank_four_frattini_dihedral_marking

/-- info: 'Erdos1160.exists_rank_four_frattini_orbit_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_rank_four_frattini_orbit_generators

/-- info: 'Erdos1160.card_rankFourFrattiniReflection_inverted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_rankFourFrattiniReflection_inverted

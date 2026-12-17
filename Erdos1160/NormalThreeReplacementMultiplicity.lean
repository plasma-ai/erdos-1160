module

public import Erdos1160.NormalThreeReplacementCount
import Erdos1160.NormalThreeReplacementRigidity
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Multiplicity of cyclic order-four replacements

The kernels coming from distinct inputs commute. In each presentation the
other kernels have even left coordinate. Reducing the coordinates modulo
two, then using the squares, detects every coordinate of their product.
-/

@[expose] public section

namespace Erdos1160

open SemidirectProduct

private theorem cyclic_four_product_card_le {I : Type*} {H : Type} [Finite I] [Group H] [Finite H]
    (P : I → Type) [∀ i, Group (P i)]
    (χ : ∀ i, P i →* MulAut (CyclicPrime 4))
    (e : ∀ i, ((CyclicPrime 4) ⋊[χ i] P i) ≃* H)
    (hdistinct : ∀ i j, i ≠ j → ¬ ∃ u : P j ≃* P i, ∀ p, χ i (u p) = χ j p) :
    4 ^ Nat.card I ≤ Nat.card H := by
  classical
  let N := CyclicPrime 4
  let r : N := Multiplicative.ofAdd (1 : ZMod 4)
  have hr : orderOf r = 4 := ZMod.addOrderOf_one 4
  have htop : Subgroup.zpowers r = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top _).mp
    rw [Nat.card_zpowers, hr, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let μ : N →* CyclicPrime 2 :=
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative
  let k (i : I) : N →* H := (e i).toMonoidHom.comp inl
  let action (i : I) : H →* MulAut N :=
    (χ i).comp (rightHom.comp (e i).symm.toMonoidHom)
  let U : Subgroup H := ⨅ i, (action i).ker
  have haction (i j : I) : action i (k j r) = 1 := by
    let u := (e j).trans (e i).symm
    have hx : orderOf (u (inl r)) = 4 := by
      rw [MulEquiv.orderOf_eq, orderOf_injective inl inl_injective, hr]
    have hn : (Subgroup.zpowers (inl (φ := χ j) r)).Normal := by
      rw [zpowers_inl_cyclic_four, range_inl_eq_ker_rightHom]
      infer_instance
    have hxN : (Subgroup.zpowers (u (inl r))).Normal := by
      change (Subgroup.zpowers (u.toMonoidHom (inl r))).Normal
      rw [← MonoidHom.map_zpowers]
      exact hn.map u.toMonoidHom u.surjective
    exact normal_cyclic_four_generator_right_action_eq_one (χ i) hx hxN
  have hk (j : I) (v : N) : k j v ∈ U := by
    apply Subgroup.mem_iInf.mpr
    intro i
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop.ge (Subgroup.mem_top v))
    change action i (k j (r ^ b)) = 1
    rw [map_zpow, map_zpow, haction, one_zpow]
  let l (i : I) : U →* N :=
    { toFun := fun h => ((e i).symm h.val).left
      map_one' := by simp
      map_mul' := fun h g => by
        have hh : action i h.val = 1 := (Subgroup.mem_iInf.mp h.property i)
        change (((e i).symm (h.val * g.val))).left = _
        rw [map_mul]
        change ((e i).symm h.val).left * action i h.val (((e i).symm g.val).left) = _
        simp [hh] }
  let kU (i : I) : N →* U := (k i).codRestrict U (hk i)
  have hcomm : Pairwise fun i j : I => ∀ x y, Commute (kU i x) (kU j y) := by
    intro i j _ x y
    apply (commute_map_iff U.subtype_injective).mp
    change Commute (k i x) (k j y)
    apply (commute_map_iff (e i).symm.injective).mp
    have hy : action i (k j y) = 1 := (Subgroup.mem_iInf.mp (hk j y) i)
    have hx : (e i).symm (k i x) = inl x := (e i).symm_apply_apply _
    rw [hx]
    change (inl x : N ⋊[χ i] P i) * (e i).symm (k j y) =
      (e i).symm (k j y) * inl x
    apply SemidirectProduct.ext
    · simp [show (χ i) ((e i).symm (k j y)).right = 1 from hy, mul_comm]
    · simp
  let : Fintype I := Fintype.ofFinite I
  let F : (I → N) →* U := MonoidHom.noncommPiCoprod kU hcomm
  let Q (i : I) : (I → N) →* N := (l i).comp F
  have hQ (i j : I) (v : N) : Q i (Pi.mulSingle j v) = ((e i).symm (k j v)).left := by
    change (l i) (F (Pi.mulSingle j v)) = _
    rw [MonoidHom.noncommPiCoprod_mulSingle]
    rfl
  have hparity (i : I) : μ.comp (Q i) = μ.comp (Pi.evalMonoidHom (fun _ : I => N) i) := by
    apply MonoidHom.pi_ext
    intro j v
    change μ (Q i (Pi.mulSingle j v)) = μ (Pi.mulSingle (M := fun _ : I => N) j v i)
    rw [hQ]
    by_cases h : j = i
    · subst j
      change μ (((e i).symm ((e i) (inl v))).left) = _
      rw [MulEquiv.symm_apply_apply, left_inl, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne (Ne.symm h), map_one]
      have hr : μ (((e i).symm (k j r)).left) = 1 := by
        let u := (e j).trans (e i).symm
        let z := (u (inl r)).left
        have hz : μ z = 1 ∨ z = r ∨ z = r⁻¹ := by
          exact (by decide : ∀ z : N, μ z = 1 ∨ z = r ∨ z = r⁻¹) z
        rcases hz with hz | hz | hz
        · exact hz
        · apply False.elim (hdistinct i j (Ne.symm h) _)
          apply normal_cyclic_four_recover_marked_complement_of_left_order (χ j) (χ i) u
          rw [show (u (inl r)).left = r from hz]
          exact ZMod.addOrderOf_one 4
        · apply False.elim (hdistinct i j (Ne.symm h) _)
          apply normal_cyclic_four_recover_marked_complement_of_left_order (χ j) (χ i) u
          rw [show (u (inl r)).left = r⁻¹ from hz, orderOf_inv]
          exact ZMod.addOrderOf_one 4
      have hhom : (μ.comp ((l i).comp (kU j))) r = 1 := hr
      obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop.ge (Subgroup.mem_top v))
      change (μ.comp ((l i).comp (kU j))) (r ^ b) = 1
      rw [map_zpow, hhom, one_zpow]
  have hp (i : I) (v : I → N) : μ (Q i v) = μ (v i) := DFunLike.congr_fun (hparity i) v
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_one F).mpr
    intro v hv
    have hv' (i : I) : Q i v = 1 := by
      change (l i) (F v) = 1
      rw [hv, map_one]
    have hs (i : I) : ∃ w : N, v i = w ^ 2 := by
      apply (by decide : ∀ z : N, μ z = 1 → ∃ w : N, z = w ^ 2)
      rw [← hp i, hv', map_one]
    choose w hw using hs
    have hvw : v = w ^ 2 := funext hw
    funext i
    have hsq : (Q i w) ^ 2 = (w i) ^ 2 :=
      (by decide : ∀ x y : N, μ x = μ y → x ^ 2 = y ^ 2) _ _ (hp i w)
    rw [hw i, ← hsq, ← map_pow, ← hvw, hv']
    rfl
  have hle := Nat.card_le_card_of_injective (U.subtype.comp F)
    (U.subtype_injective.comp hinj)
  rwa [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hle

/-- A match replaces the cyclic kernel of order three by a cyclic kernel of
order four with the transported action. -/
def HasCyclicFourReplacementMatch (H G : FiniteGrp.{0}) : Prop :=
  ∃ (P : FiniteGrp.{0}) (φ : P →* MulAut (CyclicPrime 3)),
    Nonempty (G ≃* (CyclicPrime 3 ⋊[φ] P)) ∧
    Nonempty ((CyclicPrime 4 ⋊[cyclicFourActionEquiv.toMonoidHom.comp φ] P) ≃* H)

/-- A binary group of order `2^(a+2)` matches at most `(a+2)/2` distinct
isomorphism classes of order `3 * 2^a`. -/
theorem gWith_cyclic_four_replacement_match_le (a : ℕ) {H : FiniteGrp.{0}}
    (hH : Nat.card H = 2 ^ (a + 2)) :
    gWith (HasCyclicFourReplacementMatch H) (3 * 2 ^ a) ≤ (a + 2) / 2 := by
  classical
  let X := classesWith (HasCyclicFourReplacementMatch H) (3 * 2 ^ a)
  let : Finite X := classesWith_finite _ _
  have hrep (c : X) : ∃ (G P : FiniteGrp.{0}) (φ : P →* MulAut (CyclicPrime 3)),
      Nonempty (G ≃* (CyclicPrime 3 ⋊[φ] P)) ∧
      Nonempty ((CyclicPrime 4 ⋊[cyclicFourActionEquiv.toMonoidHom.comp φ] P) ≃* H) ∧
      cls G = c.val := by
    obtain ⟨G, ⟨_, P, φ, hG, hH⟩, hc⟩ := c.property
    exact ⟨G, P, φ, hG, hH, hc⟩
  choose G P φ hG hmatch hcls using hrep
  let χ (i : X) := cyclicFourActionEquiv.toMonoidHom.comp (φ i)
  let e (i : X) : (CyclicPrime 4 ⋊[χ i] P i) ≃* H := (hmatch i).some
  have hd (i j : X) (hij : i ≠ j) : ¬ ∃ u : P j ≃* P i, ∀ p, χ i (u p) = χ j p := by
    rintro ⟨u, hu⟩
    have hφ (p : P j) : φ i (u p) = φ j p := by
      apply cyclicFourActionEquiv.injective
      change χ i (u p) = χ j p
      exact hu p
    let v := SemidirectProduct.congr (φ₁ := φ j) (φ₂ := φ i)
      (MulEquiv.refl (CyclicPrime 3)) u (fun p => by rw [hφ]; rfl)
    apply hij
    apply Subtype.ext
    exact (hcls i).symm.trans (((cls_eq_iff _ _).mpr
      ⟨(hG i).some.trans (v.symm.trans (hG j).some.symm)⟩).trans (hcls j))
  have hle := cyclic_four_product_card_le (I := ↥X) (H := H) (fun i => (P i : Type)) χ e hd
  rw [show 4 = 2 ^ 2 by decide, ← pow_mul, hH, Nat.pow_le_pow_iff_right (by decide)] at hle
  change Nat.card X ≤ _
  omega

/-- An endpoint at which two or more distinct original classes can be
recovered from the cyclic order-four replacements. -/
def HasMultipleCyclicFourReplacementMatches (a : ℕ) (H : FiniteGrp.{0}) : Prop :=
  2 ≤ gWith (HasCyclicFourReplacementMatch H) (3 * 2 ^ a)

/-- Charge the first match to the cyclic order-four endpoint family. Only
endpoints with multiple matches incur the additional multiplicity cost. -/
theorem normal_three_le_of_cyclic_four_replacement_multiplicity (a : ℕ) :
    gWith HasNormalThree (3 * 2 ^ a) ≤
      gWith HasNormalCyclicFourOutsideFrattini (2 ^ (a + 2)) +
        ((a + 2) / 2 - 1) * gWith (HasMultipleCyclicFourReplacementMatches a) (2 ^ (a + 2)) := by
  classical
  let X := classesWith HasNormalThree (3 * 2 ^ a)
  let Y := classesWith HasNormalCyclicFourOutsideFrattini (2 ^ (a + 2))
  let Z := classesWith (HasMultipleCyclicFourReplacementMatches a) (2 ^ (a + 2))
  let : Finite X := classesWith_finite _ _
  let : Finite Y := classesWith_finite _ _
  let : Finite Z := classesWith_finite _ _
  have hrep (x : X) : ∃ G H : FiniteGrp.{0}, cls G = x.val ∧
      Nat.card H = 2 ^ (a + 2) ∧ HasNormalCyclicFourOutsideFrattini H ∧
      HasCyclicFourReplacementMatch H G := by
    obtain ⟨G, ⟨hG, hthree⟩, hx⟩ := x.property
    obtain ⟨P, hP, _, φ, hφ⟩ :=
      exists_normal_three_semidirect (fun _ => True) hG (hasNormalThree_with_complement hG hthree)
    let χ := cyclicFourActionEquiv.toMonoidHom.comp φ
    let : Finite (CyclicPrime 4 ⋊[χ] P) :=
      Finite.of_equiv (CyclicPrime 4 × P) equivProd.symm
    let H := FiniteGrp.of (CyclicPrime 4 ⋊[χ] P)
    have hH : Nat.card H = 2 ^ (a + 2) := by
      change Nat.card (CyclicPrime 4 ⋊[χ] P) = _
      rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod, hP, pow_add, Nat.mul_comm]
      rfl
    let r : CyclicPrime 4 := Multiplicative.ofAdd (1 : ZMod 4)
    have hr : orderOf r = 4 := ZMod.addOrderOf_one 4
    have hn : (Subgroup.zpowers (inl (φ := χ) r)).Normal := by
      rw [zpowers_inl_cyclic_four, range_inl_eq_ker_rightHom]
      infer_instance
    exact ⟨G, H, hx, hH, ⟨inl r, (orderOf_injective inl inl_injective r).trans hr, hn,
      normal_cyclic_four_replacement_generator_not_mem_frattini χ⟩,
      P, φ, hφ, ⟨MulEquiv.refl H⟩⟩
  choose G H hg hcard hcyclic hmatch using hrep
  let f (x : X) : Y := ⟨cls (H x), H x, ⟨hcard x, hcyclic x⟩, rfl⟩
  have hy (y : Y) : ∃ K : FiniteGrp.{0}, Nat.card K = 2 ^ (a + 2) ∧ cls K = y.val := by
    obtain ⟨K, ⟨hK, _⟩, hy⟩ := y.property
    exact ⟨K, hK, hy⟩
  choose K hk hcls using hy
  let B (y : Y) := {x : X // f x = y}
  have hfiber (y : Y) : Nat.card (B y) ≤ gWith (HasCyclicFourReplacementMatch (K y)) (3 * 2 ^ a) := by
    let V := classesWith (HasCyclicFourReplacementMatch (K y)) (3 * 2 ^ a)
    let : Finite V := classesWith_finite _ _
    have hin (b : B y) : b.val.val ∈ V := by
      have he : cls (H b.val) = cls (K y) :=
        (congrArg Subtype.val b.property).trans (hcls y).symm
      obtain ⟨u⟩ := (cls_eq_iff _ _).mp he
      obtain ⟨P, φ, hφ, ⟨h⟩⟩ := hmatch b.val
      have horder : Nat.card (G b.val) = 3 * 2 ^ a := by
        obtain ⟨G', ⟨hG', _⟩, hcl⟩ := b.val.property
        obtain ⟨v⟩ := (cls_eq_iff _ _).mp ((hg b.val).trans hcl.symm)
        exact (Nat.card_congr v.toEquiv).trans hG'
      exact ⟨G b.val, ⟨horder, P, φ, hφ, ⟨h.trans u⟩⟩, hg b.val⟩
    let j (b : B y) : V := ⟨b.val.val, hin b⟩
    exact Nat.card_le_card_of_injective j
      (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun v : V => v.val) he)))
  let D := {y : Y // 2 ≤ Nat.card (B y)}
  have hD : Nat.card D ≤ Nat.card Z := by
    have hin (y : D) : y.val.val ∈ Z :=
      ⟨K y, ⟨hk y, y.property.trans (hfiber y)⟩, hcls y⟩
    let j (y : D) : Z := ⟨y.val.val, hin y⟩
    exact Nat.card_le_card_of_injective j
      (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : Z => z.val) he)))
  let : Fintype Y := Fintype.ofFinite Y
  let (y : Y) : Fintype (B y) := Fintype.ofFinite (B y)
  have hsum : Nat.card X = ∑ y : Y, Nat.card (B y) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Nat.card_eq_fintype_card]
    apply Finset.sum_congr rfl
    intro y _
    exact Fintype.card_congr (Equiv.refl (B y))
  let cost := (a + 2) / 2 - 1
  have hpoint (y : Y) : Nat.card (B y) ≤ 1 + if 2 ≤ Nat.card (B y) then cost else 0 := by
    have h := (hfiber y).trans (gWith_cyclic_four_replacement_match_le a (hk y))
    split <;> dsimp [cost] <;> omega
  have hindicator : (∑ y : Y, if 2 ≤ Nat.card (B y) then cost else 0) = Nat.card D * cost := by
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun y : Y => 2 ≤ Nat.card (B y))).symm
  change Nat.card X ≤ Nat.card Y + cost * Nat.card Z
  calc
    Nat.card X = ∑ y : Y, Nat.card (B y) := hsum
    _ ≤ ∑ y : Y, (1 + if 2 ≤ Nat.card (B y) then cost else 0) :=
      Finset.sum_le_sum (fun y _ => hpoint y)
    _ = Nat.card Y + Nat.card D * cost := by
      rw [Finset.sum_add_distrib, hindicator, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      exact congrArg (fun n : ℕ => n + Nat.card D * cost)
        (Nat.card_eq_fintype_card (α := ↥Y)).symm
    _ ≤ Nat.card Y + cost * Nat.card Z := by
      rw [mul_comm cost]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right cost hD) _

/-- The full comparison follows if the extra matches and the classes without
a normal Sylow three fit among the binary endpoints outside the replacement family. -/
theorem g_three_mul_two_pow_le_of_cyclic_four_collision_budget (a : ℕ)
    (hbudget : ((a + 2) / 2 - 1) *
        gWith (HasMultipleCyclicFourReplacementMatches a) (2 ^ (a + 2)) +
      gWith (fun G => ¬ HasNormalThree G) (3 * 2 ^ a) ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (a + 2))) :
    g (3 * 2 ^ a) ≤ g (2 ^ (a + 2)) :=
  g_three_mul_two_pow_le_of_normal_three_replacement_bound a _
    (normal_three_le_of_cyclic_four_replacement_multiplicity a) hbudget

end Erdos1160

/-- info: 'Erdos1160.gWith_cyclic_four_replacement_match_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_cyclic_four_replacement_match_le

/-- info: 'Erdos1160.normal_three_le_of_cyclic_four_replacement_multiplicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_le_of_cyclic_four_replacement_multiplicity

/-- info: 'Erdos1160.g_three_mul_two_pow_le_of_cyclic_four_collision_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_mul_two_pow_le_of_cyclic_four_collision_budget

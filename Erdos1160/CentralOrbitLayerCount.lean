module

public import Erdos1160.NormalizedSectionGeneratorCount
public import Mathlib.GroupTheory.Rank
import all Erdos1160.GroupExtensionCount
import Erdos1160.HallCosetTransition
import Erdos1160.RelativeHallWordSection
import Mathlib.GroupTheory.FixedPointFree

/-!
# Counting a central layer over one moving orbit

One cross commutator per fixed generator determines the transitions on the
whole moving orbit. The other transitions are recorded on the fixed cosets.
-/

@[expose] public section

open CategoryTheory Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- A central extension with a fixed subgroup lift and two lifts related by the rotation. -/
structure CentralOrbitLayerChart (W Q : Type) [Group W] [Group Q]
    (H : Subgroup Q) (x y : Q) (b : MulAut W) (E : FiniteGrp.{0}) where
  extension : GroupExtension W E Q
  fixedLift : H →* E
  rotation : MulAut E
  movingLift : E
  fixedLift_right (h : H) : extension.rightHom (fixedLift h) = h.val
  rotation_fixed (h : H) : rotation (fixedLift h) = fixedLift h
  movingLift_right : extension.rightHom movingLift = x
  rotation_movingLift_right : extension.rightHom (rotation movingLift) = y
  rotation_inl (w : W) : rotation (extension.inl w) = extension.inl (b w)
  central (w : W) (e : E) : Commute (extension.inl w) e

private theorem central_conjAct_eq_one {W Q : Type} [Group W] [Group Q]
    {E : FiniteGrp.{0}} {H : Subgroup Q} {x y : Q} {b : MulAut W}
    (U : CentralOrbitLayerChart W Q H x y b E) (e : E) : U.extension.conjAct e = 1 := by
  apply MulEquiv.ext
  intro w
  apply U.extension.inl_injective
  rw [U.extension.inl_conjAct_comm]
  change e * U.extension.inl w * e⁻¹ = U.extension.inl w
  rw [(U.central w e).symm.eq, mul_assoc, mul_inv_cancel, mul_one]

/-- Count central extensions over a fixed quotient with a commuting fixed
subgroup and one orbit of two moving generators. -/
theorem gWith_central_orbit_layer_le {W Q J : Type} [Group W] [Finite W] [Group Q] [Finite Q]
    [Finite J] (H D : Subgroup Q) [D.Normal] (z : J → H)
    (hz : closure (Set.range z) = ⊤) (x y : Q) (b : MulAut W)
    (hD : closure (Set.range (fun i : Bool => if i then y else x)) = D)
    (hHD : H ⊔ D = ⊤) (hcomm : ∀ (v : D) (h : H), Commute (v : Q) (h : Q)) :
    gWith (fun E => Nonempty (CentralOrbitLayerChart W Q H x y b E))
      (Nat.card W * Nat.card Q) ≤ Nat.card W ^ (Nat.card J + 2 * H.index) := by
  classical
  let v (i : Bool) := if i then y else x
  let f := FreeGroup.lift v
  have hr : f.range = D := by rw [FreeGroup.range_lift_eq_closure, hD]
  let C := Quotient (QuotientGroup.rightRel H)
  let c₁ : C := Quotient.mk'' (1 : Q)
  have hex (c : C) : ∃ w : FreeGroup Bool, (Quotient.mk'' (f w) : C) = c := by
    obtain ⟨q, rfl⟩ := Quotient.exists_rep c
    have hq : q ∈ H ⊔ D := hHD.symm ▸ mem_top q
    obtain ⟨h, hh, d, hd, rfl⟩ := mem_sup_of_normal_right.mp hq
    obtain ⟨w, rfl⟩ : d ∈ f.range := hr.symm ▸ hd
    exact ⟨w, (hallRightCoset_mk_mul_left H ⟨h, hh⟩ (f w)).symm⟩
  choose words hwords using hex
  let word (c : C) : FreeGroup Bool := if c = c₁ then 1 else words c
  let rep (c : C) := f (word c)
  have hrep (c : C) : (Quotient.mk'' (rep c) : C) = c := by
    by_cases h : c = c₁
    · simp [rep, word, h, c₁]
    · simpa only [rep, word, ite_eq_right h] using hwords c
  have hrep₁ : rep c₁ = 1 := by simp [rep, word]
  have hrepD (c : C) : rep c ∈ D := hr ▸ (show rep c ∈ f.range from ⟨word c, rfl⟩)
  let left (u : Q) : H :=
    ⟨u * (rep (Quotient.mk'' u))⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact' (hrep _))⟩
  have hleft (u : Q) : (left u : Q) * rep (Quotient.mk'' u) = u := by
    change (u * (rep _ )⁻¹) * rep _ = u
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hleft_mul (h : H) (u : Q) : left ((h : Q) * u) = h * left u := by
    apply Subtype.ext
    change ((h : Q) * u) * (rep (Quotient.mk'' ((h : Q) * u)))⁻¹ =
      (h : Q) * (u * (rep (Quotient.mk'' u))⁻¹)
    rw [hallRightCoset_mk_mul_left H h u, mul_assoc]
  have hleft_rep (c : C) : left (rep c) = 1 := by
    apply Subtype.ext
    change rep c * (rep (Quotient.mk'' (rep c)))⁻¹ = 1
    rw [hrep, mul_inv_cancel]
  let q := Sum.elim (H.subtype ∘ z) v
  have hq : closure (Set.range q) = ⊤ := by
    apply top_unique
    rw [← hHD]
    apply sup_le
    · rw [← H.range_subtype, ← Subgroup.map_top, ← hz, MonoidHom.map_closure, ← Set.range_comp]
      exact closure_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl j, rfl⟩)
    · rw [← hD]
      exact closure_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩)
  let P (E : FiniteGrp.{0}) := Nonempty (CentralOrbitLayerChart W Q H x y b E)
  let X := classesWith P (Nat.card W * Nat.card Q)
  have hchoose (i : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = i.val := by
    obtain ⟨E, ⟨_, hchart⟩, hclass⟩ := i.property
    exact ⟨E, hchart, hclass⟩
  choose E hE hclass using hchoose
  let U (i : X) := (hE i).some
  let a (i : X) (j : Bool) := if j then (U i).rotation (U i).movingLift else (U i).movingLift
  have ha (i : X) (j : Bool) : (U i).extension.rightHom (a i j) = v j := by
    cases j
    · exact (U i).movingLift_right
    · exact (U i).rotation_movingLift_right
  let r (i : X) (c : C) := FreeGroup.lift (a i) (word c)
  have hr_right (i : X) (c : C) : (U i).extension.rightHom (r i c) = rep c := by
    have hh : (U i).extension.rightHom.comp (FreeGroup.lift (a i)) = f := by
      apply FreeGroup.lift.symm.injective
      funext j
      simpa only [f, FreeGroup.lift_symm_apply, Function.comp_apply, MonoidHom.comp_apply,
        FreeGroup.lift_apply_of] using ha i j
    exact DFunLike.congr_fun hh (word c)
  let s (i : X) : (U i).extension.Section :=
    ⟨fun u => (U i).fixedLift (left u) * r i (Quotient.mk'' u), by
      intro u
      rw [map_mul, (U i).fixedLift_right, hr_right, hleft]⟩
  have hs₁ (i : X) : s i 1 = 1 := by
    change (U i).fixedLift (left 1) * r i c₁ = 1
    rw [show left 1 = 1 from hrep₁ ▸ hleft_rep c₁, map_one, one_mul]
    simp [r, word]
  have hs_rep (i : X) (c : C) : s i (rep c) = r i c := by
    change (U i).fixedLift (left (rep c)) * r i (Quotient.mk'' (rep c)) = _
    rw [hleft_rep, hrep, map_one, one_mul]
  have hs_left (i : X) (h : H) (u : Q) : s i ((h : Q) * u) = (U i).fixedLift h * s i u := by
    change (U i).fixedLift (left ((h : Q) * u)) * r i (Quotient.mk'' ((h : Q) * u)) =
      (U i).fixedLift h * ((U i).fixedLift (left u) * r i (Quotient.mk'' u))
    rw [hleft_mul, hallRightCoset_mk_mul_left H h u, map_mul, mul_assoc]
  have hxD : x ∈ D := hD ▸ subset_closure ⟨false, rfl⟩
  have hcross (i : X) (j : J) : ∃ w : W,
      (U i).extension.inl w = ⁅(U i).fixedLift (z j), (U i).movingLift⁆ := by
    change ⁅(U i).fixedLift (z j), (U i).movingLift⁆ ∈ (U i).extension.inl.range
    rw [(U i).extension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
      map_commutatorElement, (U i).fixedLift_right, (U i).movingLift_right]
    exact (hcomm ⟨x, hxD⟩ (z j)).symm.commutator_eq
  choose cross hcross_eq using hcross
  let shift (i : X) (j : J) := FreeGroup.lift (fun t : Bool => if t then b (cross i j) else cross i j)
  have hrotate (i : X) (j : J) (t : Bool) :
      MulAut.conj ((U i).fixedLift (z j)) (a i t) =
        (U i).extension.inl (shift i j (FreeGroup.of t)) * a i t := by
    rw [conj_eq_commutatorElement_mul]
    change _ = (U i).extension.inl
      (FreeGroup.lift (fun t : Bool => if t then b (cross i j) else cross i j) (FreeGroup.of t)) * a i t
    rw [FreeGroup.lift_apply_of]
    cases t
    · change ⁅(U i).fixedLift (z j), (U i).movingLift⁆ * (U i).movingLift =
        (U i).extension.inl (cross i j) * (U i).movingLift
      rw [hcross_eq]
    · have h := congrArg (U i).rotation (hcross_eq i j)
      rw [(U i).rotation_inl, map_commutatorElement, (U i).rotation_fixed] at h
      exact congrArg (· * a i true) h.symm
  have hrotate_word (i : X) (j : J) (w : FreeGroup Bool) :
      MulAut.conj ((U i).fixedLift (z j)) (FreeGroup.lift (a i) w) =
        (U i).extension.inl (shift i j w) * FreeGroup.lift (a i) w := by
    let p : FreeGroup Bool →* E i :=
      { toFun := fun u => (U i).extension.inl (shift i j u) * FreeGroup.lift (a i) u
        map_one' := by simp
        map_mul' := fun u v => by
          simp only [map_mul]
          rw [mul_assoc, ← mul_assoc ((U i).extension.inl (shift i j v)),
            (U i).central (shift i j v) (FreeGroup.lift (a i) u) |>.eq]
          simp only [mul_assoc] }
    have h : (MulAut.conj ((U i).fixedLift (z j))).toMonoidHom.comp (FreeGroup.lift (a i)) = p := by
      apply FreeGroup.lift.symm.injective
      funext t
      simp only [FreeGroup.lift_symm_apply, Function.comp_apply, MonoidHom.comp_apply,
        FreeGroup.lift_apply_of, MulEquiv.coe_toMonoidHom]
      change MulAut.conj ((U i).fixedLift (z j)) (a i t) =
        (U i).extension.inl (shift i j (FreeGroup.of t)) * FreeGroup.lift (a i) (FreeGroup.of t)
      simp only [FreeGroup.lift_apply_of]
      exact hrotate i j t
    exact DFunLike.congr_fun h w
  have hs_cross (i : X) (c : C) (j : J) :
      (s i).kernelCoordinate (s i (rep c) * (U i).fixedLift (z j)) = (shift i j (word c))⁻¹ := by
    apply (U i).extension.inl_injective
    rw [GroupExtension.Section.inl_kernelCoordinate, map_mul, (s i).rightHom_section,
      (U i).fixedLift_right, (hcomm ⟨rep c, hrepD c⟩ (z j)).eq, hs_left, hs_rep, map_inv]
    have he := hrotate_word i j (word c)
    rw [conj_eq_commutatorElement_mul, mul_right_cancel_iff] at he
    rw [← he]
    simp only [r, commutatorElement_def, mul_inv_rev, inv_inv]
    group
  let l (i : X) := Sum.elim ((U i).fixedLift ∘ z) (a i)
  let code (i : X) : (J → W) × (C → Bool → W) :=
    (cross i, fun c t => (s i).kernelCoordinate (s i (rep c) * a i t))
  have hinj : Function.Injective code := by
    intro i j hij
    have hshift (k : J) : shift i k = shift j k := by
      dsimp only [shift]
      rw [show cross i = cross j from congrArg Prod.fst hij]
    have heval (k : X) (t : J ⊕ Bool) : (U k).extension.rightHom (l k t) = q t := by
      rcases t with t | t
      · exact (U k).fixedLift_right (z t)
      · exact ha k t
    have hcoord (k : X) (u : Q) (e : E k) :
        (s k).kernelCoordinate (s k u * e) =
          (s k).kernelCoordinate (s k (rep (Quotient.mk'' u)) * e) := by
      let c : C := Quotient.mk'' u
      have hs := (s k).kernelCoordinate_mul_lift_left_coset H (U k).fixedLift
        (U k).fixedLift_right (hs_left k) (left u) (rep c) e
      rwa [hleft, central_conjAct_eq_one (U k), MulAut.one_apply] at hs
    have htrans (u : Q) (t : J ⊕ Bool) :
        (s i).kernelCoordinate (s i u * l i t) = (s j).kernelCoordinate (s j u * l j t) := by
      rw [hcoord i u, hcoord j u]
      rcases t with t | t
      · exact ((hs_cross i _ t).trans (congrArg (fun w : FreeGroup Bool →* W =>
          (w (word (Quotient.mk'' u)))⁻¹) (hshift t))).trans ((hs_cross j _ t).symm)
      · exact congrFun (congrFun (congrArg Prod.snd hij) (Quotient.mk'' u)) t
    have he := GroupExtension.mulEquiv_of_same_normalized_generator_data (U i).extension (U j).extension
      q hq (s i) (s j) (hs₁ i) (hs₁ j) (l i) (l j) (heval i) (heval j)
      (fun t => (central_conjAct_eq_one (U i) (l i t)).trans
        (central_conjAct_eq_one (U j) (l j t)).symm) htrans
    exact Subtype.ext ((hclass i).symm.trans (((cls_eq_iff _ _).2 he).trans (hclass j)))
  have hC : Nat.card C = H.index :=
    (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)).trans H.index_eq_card.symm
  calc
    _ ≤ Nat.card ((J → W) × (C → Bool → W)) := Nat.card_le_card_of_injective code hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card],
      ← pow_mul, hC, ← pow_add]

/-- A fixed-free rotation on the kernel supplies a unique homomorphic lift
of every pointwise fixed subgroup of the quotient. -/
theorem CentralOrbitLayerChart.of_fixedFreeKernel {W Q : Type} [Group W] [Finite W] [Group Q]
    {E : FiniteGrp.{0}} (S : GroupExtension W E Q) (H : Subgroup Q) (x : Q)
    (a : MulAut Q) (b : MulAut W) (ρ : MulAut E) (hfree : ∀ w, b w = w → w = 1)
    (hH : ∀ h : H, a (h : Q) = h) (hρQ : ∀ e, S.rightHom (ρ e) = a (S.rightHom e))
    (hρW : ∀ w, ρ (S.inl w) = S.inl (b w)) (hc : ∀ w e, Commute (S.inl w) e) :
    Nonempty (CentralOrbitLayerChart W Q H x (a x) b E) := by
  have hfix (h : H) : ∃ y : E, S.rightHom y = h ∧ ρ y = y := by
    obtain ⟨t, ht⟩ := S.rightHom_surjective (h : Q)
    have hm : t⁻¹ * ρ t ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hρQ,
        ht, hH, inv_mul_cancel]
    obtain ⟨w, hw⟩ := hm
    obtain ⟨v, hv⟩ := MonoidHom.FixedPointFree.commutatorMap_surjective
      (φ := b.toMonoidHom) hfree w
    have hvt : ρ t = t * S.inl w := by rw [hw, mul_inv_cancel_left]
    have hvw : w * b v = v := by
      change v / b v = w at hv
      rw [← hv, div_eq_mul_inv, mul_assoc, inv_mul_cancel, mul_one]
    refine ⟨t * S.inl v, ?_, ?_⟩
    · rw [map_mul, ht, S.rightHom_inl, mul_one]
    · rw [map_mul, hρW, hvt, mul_assoc, ← map_mul, hvw]
  choose lift hlift hρlift using hfix
  have huniq (h : H) (y : E) (hy : S.rightHom y = h) (hρy : ρ y = y) : lift h = y := by
    have hm : lift h / y ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_div, hlift, hy, div_self']
    obtain ⟨w, hw⟩ := hm
    have hwf : b w = w := by
      apply S.inl_injective
      rw [← hρW, hw, map_div, hρlift, hρy]
    rw [hfree w hwf, map_one] at hw
    exact div_eq_one.mp hw.symm
  let α : H →* E :=
    { toFun := lift
      map_one' := huniq 1 1 (by simp) (by simp)
      map_mul' := fun h h' => huniq (h * h') (lift h * lift h') (by
        rw [map_mul, hlift, hlift, coe_mul]) (by rw [map_mul, hρlift, hρlift]) }
  obtain ⟨t, ht⟩ := S.rightHom_surjective x
  exact ⟨⟨S, α, ρ, t, hlift, hρlift, ht, (hρQ t).trans (congrArg a ht), hρW, hc⟩⟩

/-- A central moving plane over a quotient with four fixed-subgroup cosets
costs at most two bits per fixed generator and sixteen further bits. -/
theorem gWith_central_orbit_plane_layer_le {W Q : Type} [Group W] [Finite W] [Group Q] [Finite Q]
    (H D : Subgroup Q) [D.Normal] (x y : Q) (b : MulAut W) (hW : Nat.card W = 4)
    (hindex : H.index = 4) (hD : closure (Set.range (fun i : Bool => if i then y else x)) = D)
    (hHD : H ⊔ D = ⊤) (hcomm : ∀ (v : D) (h : H), Commute (v : Q) (h : Q)) :
    gWith (fun E => Nonempty (CentralOrbitLayerChart W Q H x y b E))
      (Nat.card W * Nat.card Q) ≤ 2 ^ (2 * Group.rank H + 16) := by
  classical
  obtain ⟨J, hJ, hgen⟩ := Group.rank_spec H
  have h := gWith_central_orbit_layer_le H D (Subtype.val : J → H)
    (by simpa only [Subtype.range_coe_subtype, Finset.setOfPred_mem] using hgen) x y b hD hHD hcomm
  have hj : Nat.card J = Group.rank H := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe]
  calc
    _ ≤ _ := h
    _ = _ := by
      rw [hj, hindex, hW, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      congr 1

end Erdos1160

/-- info: 'Erdos1160.gWith_central_orbit_plane_layer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_central_orbit_plane_layer_le

/-- info: 'Erdos1160.CentralOrbitLayerChart.of_fixedFreeKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralOrbitLayerChart.of_fixedFreeKernel

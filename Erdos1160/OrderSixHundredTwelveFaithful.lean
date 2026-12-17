module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.Sylow
import Erdos1160.OrderSixHundredTwelveInvolution
import Erdos1160.OrderSixHundredTwelveNormalizerAction
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Index

/-!
# Faithful Sylow seventeen actions at order 612
-/

@[expose] public section

open CategoryTheory Equiv MulAction

namespace Erdos1160

private abbrev Points := Option (ZMod 17)
private abbrev Ambient := Perm Points

/-- The conjugation action on eighteen Sylow seventeen subgroups is faithful. -/
def HasFaithfulOrder612SylowAction (G : FiniteGrp.{0}) : Prop :=
  Nat.card (Sylow 17 G) = 18 ∧ Function.Injective (MulAction.toPermHom G (Sylow 17 G))

private theorem exists_order612_normalized_affine_action (G : FiniteGrp.{0}) (hG : Nat.card G = 612)
    [Fact (Nat.Prime 17)] (h : HasFaithfulOrder612SylowAction G) (P : Sylow 17 G) :
    ∃ f : G →* Ambient, Function.Injective f ∧
      (Subgroup.normalizer (P : Set G)).map f = order612AffineStabilizer ∧
      (∀ a b : Points, ∃ g : G, f g a = b) ∧
      ∀ g : G, f g none = none → g ∈ Subgroup.normalizer (P : Set G) := by
  classical
  obtain ⟨hX, hfaithful⟩ := h
  let X := Sylow 17 G
  let : Fintype X := Fintype.ofFinite _
  let ρ := MulAction.toPermHom G X
  let N := Subgroup.normalizer (P : Set G)
  have hN : Nat.card N = 34 := by
    have hn := N.card_mul_index
    change Nat.card N * (Subgroup.normalizer (P : Set G)).index = Nat.card G at hn
    rw [← P.card_eq_index_normalizer, hX, hG] at hn
    omega
  have hfixed (u : Perm X) (hu : u ∈ N.map ρ) : u P = P := by
    obtain ⟨g, hg, rfl⟩ := hu
    exact Sylow.smul_eq_iff_mem_normalizer.mpr hg
  obtain ⟨e, he, hmap⟩ := order612_normalizer_action_normalize
    (Nat.card_eq_fintype_card.symm.trans hX) (N.map ρ)
    ((Subgroup.card_map_of_injective hfaithful).trans hN) P hfixed
  let f : G →* Ambient := (e.permCongrHom).toMonoidHom.comp ρ
  have hf : Function.Injective f := e.permCongrHom.injective.comp hfaithful
  have hfmap : N.map f = order612AffineStabilizer := by
    change N.map ((e.permCongrHom).toMonoidHom.comp ρ) = _
    rw [← Subgroup.map_map]
    exact hmap
  have htrans (a b : Points) : ∃ g : G, f g a = b := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (e.symm a) (e.symm b)
    refine ⟨g, ?_⟩
    change e (g • e.symm a) = b
    rw [hg, e.apply_symm_apply]
  refine ⟨f, hf, hfmap, htrans, fun g hg => Sylow.smul_eq_iff_mem_normalizer.mp ?_⟩
  apply e.injective
  change e (g • e.symm none) = none at hg
  rw [← he, e.symm_apply_apply] at hg
  exact hg

private theorem exists_order612_point_swap (G : FiniteGrp.{0}) (f : G →* Ambient)
    (hD : order612AffineStabilizer ≤ f.range)
    (htrans : ∀ a b : Points, ∃ g : G, f g a = b) :
    ∃ t : f.range, (t : Ambient) none = some 0 ∧ (t : Ambient) (some 0) = none := by
  obtain ⟨g, hg⟩ := htrans none (some 0)
  cases h : (f g).symm none with
  | none =>
    have hn : none = (f g) none := (f g).symm_apply_eq.mp h
    rw [hg] at hn
    contradiction
  | some a =>
    obtain ⟨u, hu⟩ := order612AffineStabilizer_transitive 0 a
    have huRange := hD u.property
    have huNone : (u : Ambient) none = none := order612AffineStabilizer_fix_infty u.property
    have hgA : f g (some a) = none := ((f g).symm_apply_eq.mp h).symm
    refine ⟨⟨f g * (u : Ambient), f.range.mul_mem ⟨g, rfl⟩ huRange⟩, ?_, ?_⟩
    · rw [Perm.mul_apply, huNone, hg]
    · rw [Perm.mul_apply, hu, hgA]

private theorem order612_point_swap_commutes (G : FiniteGrp.{0}) (f : G →* Ambient)
    (hD : order612AffineStabilizer ≤ f.range)
    (hfix : ∀ t ∈ f.range, t none = none → t ∈ order612AffineStabilizer)
    (t : f.range) (htNone : (t : Ambient) none = some 0) (htZero : (t : Ambient) (some 0) = none) :
    (t : Ambient) * order612_inversion = order612_inversion * (t : Ambient) := by
  let i := order612_inversion
  let u := (t : Ambient) * i * (t : Ambient)⁻¹
  have hiNone : i none = none := by simp [i, order612_inversion]
  have hiZero : i (some 0) = some 0 := by simp [i, order612_inversion]
  have htInvNone : (t : Ambient)⁻¹ none = some 0 := (t : Ambient).symm_apply_eq.mpr htZero.symm
  have htInvZero : (t : Ambient)⁻¹ (some 0) = none := (t : Ambient).symm_apply_eq.mpr htNone.symm
  have hu : u ∈ f.range := f.range.mul_mem
    (f.range.mul_mem t.property (hD order612_inversion_mem)) (f.range.inv_mem t.property)
  have huNone : u none = none := by
    change (((t : Ambient) * i) * (t : Ambient)⁻¹) none = none
    rw [Perm.mul_apply, Perm.mul_apply, htInvNone, hiZero, htZero]
  have huZero : u (some 0) = some 0 := by
    change (((t : Ambient) * i) * (t : Ambient)⁻¹) (some 0) = some 0
    rw [Perm.mul_apply, Perm.mul_apply, htInvZero, hiNone, htNone]
  rcases order612AffineStabilizer_eq_one_or_inversion_of_fix_zero (hfix u hu huNone) huZero with h | h
  · have hi : i = 1 := by
      have hc := congrArg (fun p : Ambient => (t : Ambient)⁻¹ * p * (t : Ambient)) h
      simpa [u, mul_assoc] using hc
    have hn : i (some 1) ≠ (1 : Ambient) (some 1) := by decide +kernel
    exact (hn (congrArg (fun p : Ambient => p (some 1)) hi)).elim
  · exact mul_inv_eq_iff_eq_mul.mp h

private theorem order612_closure_eq_range (G : FiniteGrp.{0}) (hG : Nat.card G = 612)
    (f : G →* Ambient) (hf : Function.Injective f)
    (hD : order612AffineStabilizer ≤ f.range) (t : f.range)
    (htNone : (t : Ambient) none = some 0) :
    Subgroup.closure ((order612AffineStabilizer : Set Ambient) ∪ {(t : Ambient)}) = f.range := by
  let D := order612AffineStabilizer
  let K := Subgroup.closure ((D : Set Ambient) ∪ {(t : Ambient)})
  have hDK : D ≤ K := fun _ hu => Subgroup.subset_closure (Or.inl hu)
  have htK : (t : Ambient) ∈ K := Subgroup.subset_closure (Or.inr rfl)
  have hKRange : K ≤ f.range := by
    change Subgroup.closure ((D : Set Ambient) ∪ {(t : Ambient)}) ≤ f.range
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with hx | hx
    · exact hD hx
    · rw [Set.mem_singleton_iff.mp hx]
      exact t.property
  have hOrb : orbit K (none : Points) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    cases a with
    | none => exact mem_orbit_self _
    | some a =>
      obtain ⟨u, hu⟩ := order612AffineStabilizer_transitive 0 a
      refine mem_orbit_iff.mpr ⟨⟨(u : Ambient) * (t : Ambient), K.mul_mem (hDK u.property) htK⟩, ?_⟩
      change ((u : Ambient) * (t : Ambient)) none = some a
      rw [Perm.mul_apply, htNone, hu]
  let A := stabilizer K (none : Points)
  have hIndex : A.index = 18 := by
    change (stabilizer K (none : Points)).index = 18
    rw [index_stabilizer, hOrb, Set.ncard_univ, Finite.card_option, Nat.card_zmod]
  have hDA : D ≤ A.map K.subtype := by
    intro x hx
    exact ⟨⟨x, hDK hx⟩, mem_stabilizer_iff.mpr (order612AffineStabilizer_fix_infty hx), rfl⟩
  have hA : 34 ≤ Nat.card A := by
    have hd := Subgroup.card_le_of_le hDA
    rwa [show Nat.card D = 34 from card_order612AffineStabilizer,
      Subgroup.card_map_of_injective K.subtype_injective] at hd
  have hRange : Nat.card f.range = 612 :=
    (Nat.card_congr (MonoidHom.ofInjective hf).symm.toEquiv).trans hG
  have hK := A.card_mul_index
  rw [hIndex] at hK
  apply Subgroup.eq_of_le_of_card_ge hKRange
  rw [hRange, ← hK]
  exact Nat.mul_le_mul_right 18 hA

/-- The faithful degree-eighteen Sylow action gives at most 10321920 groups of order 612. -/
theorem gWith_faithful_order_six_hundred_twelve_sylow_action_le :
    gWith HasFaithfulOrder612SylowAction 612 ≤ 10321920 := by
  classical
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let model (t : order612MoverPermutations) :=
    cls (FiniteGrp.of (Subgroup.closure
      ((order612AffineStabilizer : Set Ambient) ∪ {(t : Ambient)})))
  have hcover : classesWith HasFaithfulOrder612SylowAction 612 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hfaithful⟩, rfl⟩
    let P : Sylow 17 G := default
    obtain ⟨f, hf, hnorm, htrans, hfix⟩ :=
      exists_order612_normalized_affine_action G hG hfaithful P
    have hD : order612AffineStabilizer ≤ f.range :=
      hnorm ▸ Subgroup.map_le_range f (Subgroup.normalizer (P : Set G))
    have hfD (t : Ambient) (ht : t ∈ f.range) (h : t none = none) :
        t ∈ order612AffineStabilizer := by
      obtain ⟨g, rfl⟩ := ht
      exact hnorm ▸ Subgroup.mem_map.mpr ⟨g, hfix g h, rfl⟩
    obtain ⟨t, htNone, htZero⟩ := exists_order612_point_swap G f hD htrans
    have hcomm := order612_point_swap_commutes G f hD hfD t htNone htZero
    have hK := order612_closure_eq_range G hG f hf hD t htNone
    refine ⟨⟨t, htNone, htZero, hcomm⟩, ?_⟩
    exact (cls_eq_iff _ _).mpr
      ⟨(MulEquiv.subgroupCongr hK).trans (MonoidHom.ofInjective hf).symm⟩
  exact ((Set.ncard_le_ncard hcover (Set.finite_range model)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)).trans
    card_order612MoverPermutations_le

end Erdos1160

/--
info: 'Erdos1160.gWith_faithful_order_six_hundred_twelve_sylow_action_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_faithful_order_six_hundred_twelve_sylow_action_le

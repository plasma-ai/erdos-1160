module

public import Erdos1160.PrimeOddPartAffine
public import Erdos1160.SolvableGLTwoSylow
public import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.Tactic.Abel

/-!
# The defining-prime Sylow subgroups of reducible three-dimensional groups
-/

@[expose] public section

namespace Erdos1160

variable {p : ℕ} [Fact p.Prime]

/-- The natural linear representation restricted to a subgroup of `GL₃(F_p)`. -/
def glThreeRepresentation (H : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod p))) :
    Representation (ZMod p) H (Fin 3 → ZMod p) :=
  (Units.coeHom (Module.End (ZMod p) (Fin 3 → ZMod p))).comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp H.subtype)

private theorem isPGroup_kernel_of_subrepresentation_and_quotient
    {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) G V) (hρ : Function.Injective ρ)
    (W : Submodule (ZMod p) V) (hW : ∀ g, W ≤ W.comap (ρ g)) :
    IsPGroup p (MonoidHom.prod (ρ.subrepresentation W hW) (ρ.quotient W hW)).ker := by
  intro g
  refine ⟨1, ?_⟩
  rw [pow_one]
  apply Subtype.ext
  change (g.val : G) ^ p = 1
  apply hρ
  rw [map_pow, map_one]
  have hg : (ρ.subrepresentation W hW g.val, ρ.quotient W hW g.val) = (1, 1) :=
    MonoidHom.mem_ker.mp g.property
  have hsub := congrArg Prod.fst hg
  have hquot := congrArg Prod.snd hg
  have hfix (x : W) : ρ g.val x.val = x.val :=
    congrArg Subtype.val (DFunLike.congr_fun hsub x)
  have hdiff (x : V) : ρ g.val x - x ∈ W :=
    (Submodule.Quotient.eq W).mp (DFunLike.congr_fun hquot (Submodule.Quotient.mk x))
  have hpow (x : V) (n : ℕ) :
      (ρ g.val ^ n) x = x + (n : ZMod p) • (ρ g.val x - x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, hfix ⟨_, hdiff x⟩,
        Nat.cast_succ, add_smul, one_smul]
      abel
  ext x
  rw [hpow, ZMod.natCast_self, zero_smul, add_zero, Module.End.one_apply]

private noncomputable def representationToMatrix {G V : Type*} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V] {n : ℕ}
    (ρ : Representation (ZMod p) G V) (hd : Module.finrank (ZMod p) V = n) :
    G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p) :=
  (Matrix.GeneralLinearGroup.toLin'
    (Module.finBasisOfFinrankEq (ZMod p) V hd)).symm.toMonoidHom.comp ρ.toHomUnits

private theorem ker_representationToMatrix {G V : Type*} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V] {n : ℕ}
    (ρ : Representation (ZMod p) G V) (hd : Module.finrank (ZMod p) V = n) :
    (representationToMatrix ρ hd).ker = ρ.ker := by
  let e := (Matrix.GeneralLinearGroup.toLin' (Module.finBasisOfFinrankEq (ZMod p) V hd)).symm
  change (e.toMonoidHom.comp ρ.toHomUnits).ker = ρ.ker
  rw [MonoidHom.ker_comp_of_injective _ _ e.injective]
  ext g
  change ρ.toHomUnits g = 1 ↔ ρ g = 1
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

private theorem normal_sylow_image_in_small_dimension {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {n : ℕ} (hp5 : 5 ≤ p) (hn : n = 1 ∨ n = 2)
    (f : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (P : Sylow p G) :
    (P.mapSurjective f.rangeRestrict_surjective).toSubgroup.Normal := by
  rcases hn with rfl | rfl
  · let e : Matrix.GeneralLinearGroup (Fin 1) (ZMod p) ≃* (ZMod p)ˣ :=
      Units.mapEquiv (Matrix.uniqueRingEquiv (m := Fin 1) (A := ZMod p)).toMulEquiv
    let : IsMulCommutative f.range := ⟨⟨fun a b => by
      apply Subtype.ext
      apply e.injective
      change e (a.val * b.val) = e (b.val * a.val)
      rw [map_mul, map_mul, mul_comm]⟩⟩
    infer_instance
  · let : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
    exact sylow_normal_of_solvable_gl_two hp5 f.range _

private theorem normal_sylow_of_block_images {G A B : Type*} [Group G] [Group A] [Group B]
    [Finite G] (P : Sylow p G) (f : G →* A) (g : G →* B)
    (hf : (P.mapSurjective f.rangeRestrict_surjective).toSubgroup.Normal)
    (hg : (P.mapSurjective g.rangeRestrict_surjective).toSubgroup.Normal)
    (hker : IsPGroup p (f.prod g).ker) :
    P.toSubgroup.Normal := by
  let P₁ := P.mapSurjective f.rangeRestrict_surjective
  let P₂ := P.mapSurjective g.rangeRestrict_surjective
  let : P₁.toSubgroup.Normal := hf
  let : P₂.toSubgroup.Normal := hg
  let : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let : Finite g.range := Finite.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  let Q := P₁.toSubgroup.prod P₂.toSubgroup
  let d := f.rangeRestrict.prod g.rangeRestrict
  have hQ : IsPGroup p Q := by
    obtain ⟨i, hi⟩ := P₁.isPGroup'.exists_card_eq
    obtain ⟨j, hj⟩ := P₂.isPGroup'.exists_card_eq
    apply IsPGroup.of_card (n := i + j)
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, hi, hj, pow_add]
  have hdker : d.ker = (f.prod g).ker := by
    change (f.rangeRestrict.prod g.rangeRestrict).ker = _
    rw [MonoidHom.ker_prod, MonoidHom.ker_prod, MonoidHom.ker_rangeRestrict,
      MonoidHom.ker_rangeRestrict]
  have hd : IsPGroup p d.ker := hdker.symm ▸ hker
  have hle : P.toSubgroup ≤ Q.comap d := by
    intro x hx
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  have heq := P.is_maximal' (hQ.comap_of_ker_isPGroup d hd) hle
  rw [← heq]
  infer_instance

/-- A solvable subgroup of `GL₃(F_p)`, for `p ≥ 5`, has a normal Sylow
`p`-subgroup whenever it preserves a nonzero proper subspace. -/
theorem sylow_normal_of_reducible_solvable_gl_three (hp5 : 5 ≤ p)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod p))) [Group.IsSolvable H]
    (P : Sylow p H) (W : Submodule (ZMod p) (Fin 3 → ZMod p))
    (h0 : W ≠ ⊥) (h1 : W ≠ ⊤)
    (hW : ∀ g : H, W ≤ W.comap (glThreeRepresentation H g)) :
    P.toSubgroup.Normal := by
  classical
  let ρ := glThreeRepresentation H
  have hρ : Function.Injective ρ := Units.val_injective.comp
    (Matrix.GeneralLinearGroup.toLin.injective.comp H.subtype_injective)
  have hV : Module.finrank (ZMod p) (Fin 3 → ZMod p) = 3 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hpos := Submodule.one_le_finrank_iff.mpr h0
  have hlt : Module.finrank (ZMod p) W < 3 := by
    have hle : Module.finrank (ZMod p) W ≤ 3 := W.finrank_le.trans_eq hV
    exact lt_of_le_of_ne hle fun h => h1 (Submodule.eq_top_of_finrank_eq (h.trans hV.symm))
  have hsum := W.finrank_quotient_add_finrank
  rw [hV] at hsum
  let ρ₁ := ρ.subrepresentation W hW
  let ρ₂ := ρ.quotient W hW
  let f := representationToMatrix ρ₁ rfl
  let g := representationToMatrix ρ₂ rfl
  apply normal_sylow_of_block_images P f g
  · exact normal_sylow_image_in_small_dimension hp5 (by omega) f P
  · exact normal_sylow_image_in_small_dimension hp5 (by omega) g P
  · have heq : (f.prod g).ker = (MonoidHom.prod ρ₁ ρ₂).ker := by
      rw [MonoidHom.ker_prod, MonoidHom.ker_prod,
        show f.ker = ρ₁.ker from ker_representationToMatrix ρ₁ rfl,
        show g.ker = ρ₂.ker from ker_representationToMatrix ρ₂ rfl]
    exact heq.symm ▸ isPGroup_kernel_of_subrepresentation_and_quotient ρ hρ W hW

/-- A group of order `2^a * p` in `GL₃(F_p)` with trivial Sylow `p` core
has no nonzero proper invariant subspace when `p ≥ 5`. -/
theorem false_of_reducible_gl_three_of_trivial_sylow_core {a : ℕ} (hp5 : 5 ≤ p)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)))
    (hH : Nat.card H = 2 ^ a * p) (P : Sylow p H) (hcore : P.normalCore = ⊥)
    (W : Submodule (ZMod p) (Fin 3 → ZMod p)) (h0 : W ≠ ⊥) (h1 : W ≠ ⊤)
    (hW : ∀ g : H, W ≤ W.comap (glThreeRepresentation H g)) : False := by
  have hp2 : p ≠ 2 := by omega
  let : Group.IsSolvable H := isSolvable_of_card_two_pow_mul_prime Fact.out hp2 hH
  let : P.toSubgroup.Normal := sylow_normal_of_reducible_solvable_gl_three hp5 H P W h0 h1 hW
  have hbot : P.toSubgroup = ⊥ := P.toSubgroup.normalCore_eq_self.symm.trans hcore
  have hcard : Nat.card P.toSubgroup = p :=
    (sylow_card_index_of_card_eq_two_pow_mul_prime P hp2 hH).1
  rw [hbot, Subgroup.card_bot] at hcard
  omega

end Erdos1160

/-- info: 'Erdos1160.false_of_reducible_gl_three_of_trivial_sylow_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.false_of_reducible_gl_three_of_trivial_sylow_core

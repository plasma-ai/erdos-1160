module

public import Erdos1160.SemidirectRelatorCount
import all Erdos1160.PrimeExtensionRelatorCode
import all Erdos1160.SemidirectOddActionCover

/-!
# Complement relator corrections fixed by the normal Hall factor
-/

@[expose] public section

open SemidirectProduct Erdos1160.PrimePresentation

namespace GroupExtension.SemidirectSection

variable {N E H B : Type*} [Group N] [Group E] [Group H] [Group B]
variable {φ : B →* MulAut H} {S : GroupExtension N E (H ⋊[φ] B)}

private theorem fixed_of_inl_mem_normalizer (D : S.SemidirectSection) {n : N}
    (hn : S.inl n ∈ Subgroup.normalizer (D.normalLift.range : Set E)) (h : H) :
    (S.conjAct.comp D.normalLift) h n = n := by
  obtain ⟨v, hv⟩ := (Subgroup.mem_normalizer_iff.mp hn (D.normalLift h)).mp ⟨h, rfl⟩
  have hmap := congrArg S.rightHom hv
  simp only [map_mul, map_inv, S.rightHom_inl, D.normalLift_rightHom, one_mul, inv_one, mul_one] at hmap
  have hvh : v = h := congrArg SemidirectProduct.left hmap
  subst v
  have hc := (eq_mul_inv_iff_mul_eq.mp hv).symm
  apply S.inl_injective
  change S.inl (S.conjAct (D.normalLift h) n) = S.inl n
  rw [S.inl_conjAct_comm, ← hc, mul_inv_cancel_right]

/-- Every power and commutator correction of the complement generators is fixed by the normal factor. -/
theorem complementRelatorCode_fixed (D : S.SemidirectSection) {u : ℕ}
    {t : TriangularTuple 2 u B} (c : PrimeRelatorWords t) (j : Fin u) :
    (∀ h : H, (S.conjAct.comp D.normalLift) h (D.complementRelatorCode c j).1 =
      (D.complementRelatorCode c j).1) ∧
    (∀ i h, (S.conjAct.comp D.normalLift) h ((D.complementRelatorCode c j).2 i) =
      (D.complementRelatorCode c j).2 i) := by
  let V := (Subgroup.normalizer (D.normalLift.range : Set E)).comap S.complementPreimage.subtype
  let x := D.complementElement ∘ t.generator
  have hx (i : Fin u) : x i ∈ V := Erdos1160.complementLift_mem_normalizer D (t.generator i)
  have hπ (i : Fin u) : S.complementExtension.rightHom (x i) = t.generator i :=
    D.complementExtension_rightHom_complementElement _
  have hpref {k : ℕ} (hk : k ≤ u) (d : Fin k → Fin 2) : prefixWord x hk d ∈ V := by
    let z (i : Fin u) : V := ⟨x i, hx i⟩
    exact (map_prefixWord V.subtype z hk d) ▸ (prefixWord z hk d).property
  have hmem {a b : S.complementPreimage} (hab : a * b ∈ V) (hb : b ∈ V) : a ∈ V := by
    simpa only [mul_inv_cancel_right] using V.mul_mem hab (V.inv_mem hb)
  constructor
  · apply fixed_of_inl_mem_normalizer D
    change S.complementExtension.inl (extensionRelatorCode c S.complementExtension x j).1 ∈ V
    apply hmem (b := prefixWord x j.isLt.le (c.code j).1) _ (hpref _ _)
    rw [extensionRelatorCode_power c S.complementExtension x hπ j]
    exact V.pow_mem (hx j) _
  · intro i
    apply fixed_of_inl_mem_normalizer D
    change S.complementExtension.inl ((extensionRelatorCode c S.complementExtension x j).2 i) ∈ V
    apply hmem (b := prefixWord x (i.isLt.le.trans j.isLt.le) ((c.code j).2 i)) _ (hpref _ _)
    rw [extensionRelatorCode_commutator c S.complementExtension x hπ j i]
    exact V.mul_mem (V.mul_mem (V.mul_mem (hx _) (hx _)) (V.inv_mem (hx _))) (V.inv_mem (hx _))

end GroupExtension.SemidirectSection

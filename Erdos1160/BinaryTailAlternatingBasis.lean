module

public import Erdos1160.BinaryAlternatingBasis

import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

local notation "𝔽₂" => ZMod 2

/-- Normalize an alternating form on the tail of a coordinate space.
The change of coordinates preserves every leading coordinate. -/
theorem exists_binaryTailAlternatingBasis {d a : ℕ} (ha : a ≤ d)
    (B : LinearMap.BilinForm 𝔽₂ (Fin d → 𝔽₂)) (hB : B.IsAlt) :
    ∃ t : ℕ, 2 * t ≤ d - a ∧
      ∃ u : (Fin d → 𝔽₂) ≃ₗ[𝔽₂] (Fin d → 𝔽₂),
        (∀ v (i : Fin a), u v (Fin.castLE ha i) = v (Fin.castLE ha i)) ∧
        ∀ i j : Fin (d - a),
          B (u.symm (Pi.single (Fin.cast (Nat.add_sub_of_le ha) (Fin.natAdd a i)) 1))
            (u.symm (Pi.single (Fin.cast (Nat.add_sub_of_le ha) (Fin.natAdd a j)) 1)) =
            binaryAlternatingEntry t i.val j.val := by
  let V := Fin d → 𝔽₂
  let L := Fin a → 𝔽₂
  let T := Fin (d - a) → 𝔽₂
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ha))
  let s : V ≃ₗ[𝔽₂] L × T :=
    (LinearEquiv.funCongrLeft 𝔽₂ 𝔽₂ e).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin (d - a)) 𝔽₂ 𝔽₂)
  let tail (i : Fin (d - a)) := Fin.cast (Nat.add_sub_of_le ha) (Fin.natAdd a i)
  have hhead (v : V) (i : Fin a) : (s v).1 i = v (Fin.castLE ha i) := by
    change v (e (.inl i)) = _
    congr 1
  have htail (v : V) (i : Fin (d - a)) : (s v).2 i = v (tail i) := rfl
  have hs (i : Fin (d - a)) : s (Pi.single (tail i) 1) = (0, Pi.single i 1) := by
    apply Prod.ext
    · funext j
      rw [hhead]
      change (Pi.single (tail i) (1 : 𝔽₂) : Fin d → 𝔽₂) (Fin.castLE ha j) = 0
      apply Pi.single_eq_of_ne
      intro h
      have hv := congrArg Fin.val h
      change j.val = a + i.val at hv
      omega
    · funext j
      rw [htail]
      have hinj : Function.Injective tail := by
        intro p q hpq
        apply Fin.ext
        have hv := congrArg Fin.val hpq
        change a + p.val = a + q.val at hv
        omega
      simp only [Pi.single_apply, hinj.eq_iff]
  let inc : T →ₗ[𝔽₂] V := s.symm.toLinearMap.comp (LinearMap.inr 𝔽₂ L T)
  let Btail : LinearMap.BilinForm 𝔽₂ T := B.compl₁₂ inc inc
  have hAlt : Btail.IsAlt := fun x => hB.self_eq_zero (inc x)
  obtain ⟨t, ht, b, hb⟩ :=
    exists_binaryAlternatingBasis (d - a) (Module.finrank_fin_fun (R := 𝔽₂)) Btail hAlt
  let u := (s.trans ((LinearEquiv.refl 𝔽₂ L).prodCongr b.equivFun)).trans s.symm
  have hu (v : V) : s (u v) = ((s v).1, b.equivFun (s v).2) := by
    change s (s.symm ((s v).1, b.equivFun (s v).2)) = _
    exact s.apply_symm_apply _
  have hbcoord (i : Fin (d - a)) : b.equivFun (b i) = Pi.single i 1 := by
    funext j
    simp only [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have hinc (i : Fin (d - a)) : u.symm (Pi.single (tail i) 1) = inc (b i) := by
    apply u.injective
    apply s.injective
    rw [LinearEquiv.apply_symm_apply, hs, hu]
    have hsplit : s (inc (b i)) = (0, b i) := s.apply_symm_apply _
    rw [hsplit, hbcoord]
  refine ⟨t, ht, u, ?_, ?_⟩
  · intro v i
    rw [← hhead (u v) i, ← hhead v i, hu]
  · intro i j
    change B (u.symm (Pi.single (tail i) 1)) (u.symm (Pi.single (tail j) 1)) = _
    rw [hinc, hinc]
    exact hb i j

end Erdos1160

/-- info: 'Erdos1160.exists_binaryTailAlternatingBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binaryTailAlternatingBasis

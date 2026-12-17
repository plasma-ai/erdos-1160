module

public import Erdos1160.Order1512BlockLinear

import Erdos1160.Order3024AffineAverage
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Linear complements in the order-3024 Sylow seven normalizer
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- Moving the origins within the five blocks puts the order-twelve complement
of the marked translation in the linear coordinate group. -/
theorem exists_order3024_linear_complement (N : Subgroup (Perm Order1512Points))
    (hN : Nat.card N = 84) (hPN : zpowers order1512SevenShift ≤ N)
    (hnorm : N ≤ normalizer (zpowers order1512SevenShift : Set (Perm Order1512Points))) :
    ∃ b : Fin 5 → ZMod 7, ∃ K : Subgroup (Perm (Fin 5) × (ZMod 7)ˣ),
      Nat.card K = 12 ∧ N.map (MulAut.conj (order1512BlockTranslation b).symm) =
        zpowers order1512SevenShift ⊔ K.map order1512BlockLinearHom := by
  classical
  let P := zpowers order1512SevenShift
  let P₀ := P.subgroupOf N
  let : P₀.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hPN).mpr hnorm
  have hP₀ : Nat.card P₀ = 7 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPN).toEquiv, Nat.card_zpowers,
      order1512SevenShift_order]
  have hindex : P₀.index = 12 := by
    have h := P₀.card_mul_index
    rw [hP₀, hN] at h
    omega
  obtain ⟨L, hL⟩ := Subgroup.exists_right_complement'_of_coprime (N := P₀) (by
    rw [hP₀, hindex]
    decide)
  have hL12 : Nat.card L = 12 := by
    have h := hL.card_mul_card
    rw [hP₀, hN] at h
    omega
  let f : L →* Perm Order1512Points := N.subtype.comp L.subtype
  have hf : Function.Injective f := N.subtype_injective.comp L.subtype_injective
  choose s u b hnone hcoord using fun g : L =>
    exists_order1512_block_coordinates (f g) (hnorm (g : N).property)
  let v (g : L) (i : Fin 5) := b g ((s g).symm i)
  have hv (g h : L) (i : Fin 5) : v (g * h) (s g i) = (u g : ZMod 7) * v h i + b g i := by
    let j := (s h).symm i
    have hj : s h j = i := (s h).apply_symm_apply i
    have hzero : f h (some (j, 0)) = some (i, v h i) := by
      simpa only [hj, mul_zero, zero_add] using hcoord h j 0
    have hm : some (s (g * h) j, b (g * h) j) = some (s g i, (u g : ZMod 7) * v h i + b g i) := by
      calc
        _ = f (g * h) (some (j, 0)) := by
          simpa only [mul_zero, zero_add] using (hcoord (g * h) j 0).symm
        _ = f g (f h (some (j, 0))) := by rw [map_mul, Perm.mul_apply]
        _ = _ := by rw [hzero, hcoord g i (v h i)]
    have hs : s (g * h) j = s g i := congrArg Prod.fst (Option.some.inj hm)
    have hb : b (g * h) j = (u g : ZMod 7) * v h i + b g i :=
      congrArg Prod.snd (Option.some.inj hm)
    change b (g * h) ((s (g * h)).symm (s g i)) = _
    rw [← hs, Equiv.symm_apply_apply, hb]
  let : Fintype L := Fintype.ofFinite L
  have hL' : Fintype.card L = 12 := Fintype.card_eq_nat_card.trans hL12
  obtain ⟨w, hw⟩ := exists_order3024_affine_origins hL' s (fun g => (u g : ZMod 7)) b v hv
  let t := order1512BlockTranslation w
  let ψ := (MulAut.conj t.symm).toMonoidHom
  have hlinear (l : L) : ψ (f l) = order1512BlockLinearHom (s l, u l) := by
    apply Equiv.ext
    intro z
    change (t.symm * f l * t.symm⁻¹) z = _
    rw [Perm.mul_apply, Perm.mul_apply, show t.symm⁻¹ = t from Equiv.symm_symm t]
    change (order1512BlockTranslation w).symm (f l (order1512BlockTranslation w z)) = _
    rcases z with _ | ⟨i, x⟩
    · simp only [order1512BlockTranslation_none, hnone, order1512BlockTranslation_symm_none,
        order1512BlockLinearHom_none]
    · rw [order1512BlockTranslation_some, hcoord l i (x + w i), order1512BlockTranslation_symm_some,
        order1512BlockLinearHom_some, hw l i, mul_add, add_assoc, add_sub_cancel_right]
  have hPr : P.map ψ = P := by
    have hc : Commute t.symm order1512SevenShift := (order1512BlockTranslation_commute_shift w).inv_left
    have hψ : ψ order1512SevenShift = order1512SevenShift := by
      change t.symm * order1512SevenShift * t.symm⁻¹ = order1512SevenShift
      rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]
    change (zpowers order1512SevenShift).map ψ = zpowers order1512SevenShift
    rw [MonoidHom.map_zpowers, hψ]
  let L' := (ψ.comp f).range
  have hL'card : Nat.card L' = 12 := by
    have hi : Function.Injective (ψ.comp f) := (MulAut.conj t.symm).injective.comp hf
    exact (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).symm.trans hL12
  have hL'range : L' ≤ order1512BlockLinearHom.range := by
    rintro x ⟨l, rfl⟩
    exact ⟨(s l, u l), (hlinear l).symm⟩
  let K := L'.comap order1512BlockLinearHom
  have hKmap : K.map order1512BlockLinearHom = L' := Subgroup.map_comap_eq_self hL'range
  have hK12 : Nat.card K = 12 := by
    calc
      _ = Nat.card (K.map order1512BlockLinearHom) :=
        (Subgroup.card_map_of_injective order1512BlockLinearHom_injective).symm
      _ = 12 := hKmap.symm ▸ hL'card
  have hPmap : P₀.map N.subtype = P :=
    (Subgroup.subgroupOf_map_subtype P N).trans (inf_eq_left.mpr hPN)
  have hNL : N = P ⊔ L.map N.subtype := by
    have h := congrArg (fun H : Subgroup N => H.map N.subtype) hL.sup_eq_top
    rw [Subgroup.map_sup, Subgroup.map_top, Subgroup.range_subtype, hPmap] at h
    exact h.symm
  have hL'map : (L.map N.subtype).map ψ = L' := by
    change (L.map N.subtype).map ψ = (ψ.comp (N.subtype.comp L.subtype)).range
    rw [MonoidHom.range_comp, MonoidHom.range_comp, Subgroup.range_subtype]
  refine ⟨w, K, hK12, ?_⟩
  change N.map ψ = P ⊔ K.map order1512BlockLinearHom
  rw [hNL, Subgroup.map_sup, hPr, hL'map, hKmap]

end Erdos1160

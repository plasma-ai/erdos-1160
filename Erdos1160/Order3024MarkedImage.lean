module

public import Erdos1160.Order3024BlockComplement
public import Erdos1160.Order3024SevenCoordinates

/-!
# The faithful order-3024 image with a linear marked stabilizer
-/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

/-- The faithful Sylow action has a marked stabilizer with a linear complement of order twelve. -/
theorem exists_order3024_linearized_image (G : FiniteGrp.{0}) (hG : Nat.card G = 3024)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    ∃ I : Subgroup (Perm Order1512Points), Nonempty (G ≃* I) ∧
      ∃ K : Subgroup (Perm (Fin 5) × (ZMod 7)ˣ), Nat.card K = 12 ∧
        let N := zpowers order1512SevenShift ⊔ K.map order1512BlockLinearHom
        N = I ⊓ stabilizer (Perm Order1512Points) (none : Order1512Points) ∧
          (∀ x : Order1512Points, ∃ t ∈ I, t none = x) ∧
          ∀ M : Subgroup (Perm Order1512Points), N ≤ M → M ≤ I → M = N ∨ M = I := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  let H := normalizer (P : Set G)
  obtain ⟨h36, hfaith⟩ := order3024_radical_free_sylow_seven_faithful hG hrad
  obtain ⟨z, hzP, hz, e, he, hshift⟩ := exists_order3024_seven_coordinates G hG h36 hfaith P
  let ρ := MulAction.toPermHom G (Sylow 7 G)
  let f₀ := e.permCongrHom.toMonoidHom.comp ρ
  have hf₀ : Function.Injective f₀ := e.permCongrHom.injective.comp hfaith
  have hf₀act (g : G) (Q : Sylow 7 G) : f₀ g (e Q) = e (g • Q) := by
    change (e.permCongr (ρ g)) (e Q) = _
    simp [ρ]
  have hf₀z : f₀ z = order1512SevenShift := by
    apply Equiv.ext
    intro x
    obtain ⟨Q, rfl⟩ := e.surjective x
    exact (hf₀act z Q).trans (hshift Q)
  have hzgen : zpowers z = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr hzP)
    rw [Nat.card_zpowers, hz, order3024_sylow_seven_card hG P]
  have hf₀P : (P : Subgroup G).map f₀ = zpowers order1512SevenShift := by
    rw [← hzgen, MonoidHom.map_zpowers, hf₀z]
  obtain ⟨b, K, hK, hlin⟩ := exists_order3024_linear_complement (H.map f₀)
    ((card_map_of_injective hf₀).trans (order3024_seven_normalizer_card hG h36 P))
    (hf₀P ▸ map_mono le_normalizer) (hf₀P ▸ le_normalizer_map f₀)
  let w := (order1512BlockTranslation b).symm
  let f := (MulAut.conj w).toMonoidHom.comp f₀
  let N := zpowers order1512SevenShift ⊔ K.map order1512BlockLinearHom
  have hf : Function.Injective f := (MulAut.conj w).injective.comp hf₀
  have hfN : H.map f = N := by
    change H.map ((MulAut.conj w).toMonoidHom.comp f₀) = N
    rw [← Subgroup.map_map]
    exact hlin
  have hw : Commute w order1512SevenShift :=
    (order1512BlockTranslation_commute_shift b).inv_left
  have hfz : f z = order1512SevenShift := by
    change MulAut.conj w (f₀ z) = order1512SevenShift
    rw [hf₀z, MulAut.conj_apply, hw.eq, mul_inv_cancel_right]
  have hfP : (P : Subgroup G).map f = zpowers order1512SevenShift := by
    rw [← hzgen, MonoidHom.map_zpowers, hfz]
  have hfAct (g : G) (Q : Sylow 7 G) : f g (w (e Q)) = w (e (g • Q)) := by
    change (w * f₀ g * w⁻¹) (w (e Q)) = _
    rw [Perm.mul_apply, Perm.mul_apply, show w⁻¹ (w (e Q)) = e Q from w.symm_apply_apply _]
    exact congrArg w (hf₀act g Q)
  have hwP : w (e P) = none := by
    simpa only [he] using order1512BlockTranslation_symm_none b
  have hfix (g : G) : g ∈ H ↔ f g none = none := by
    rw [← hwP, hfAct, w.injective.eq_iff, e.injective.eq_iff]
    exact Sylow.smul_eq_iff_mem_normalizer.symm
  have hstabilizer : N = f.range ⊓ stabilizer (Perm Order1512Points) (none : Order1512Points) := by
    rw [← hfN]
    ext y
    change (∃ g ∈ H, f g = y) ↔ (∃ g, f g = y) ∧ y none = none
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, rfl⟩, (hfix g).mp hg⟩
    · rintro ⟨⟨g, rfl⟩, hg⟩
      exact ⟨g, (hfix g).mpr hg, rfl⟩
  refine ⟨f.range, ⟨MonoidHom.ofInjective hf⟩, K, hK, hstabilizer, ?_, ?_⟩
  · intro x
    let Q := e.symm (w.symm x)
    obtain ⟨g, hg⟩ := exists_smul_eq G P Q
    refine ⟨f g, ⟨g, rfl⟩, ?_⟩
    rw [← hwP, hfAct, hg]
    exact (congrArg w (e.apply_symm_apply (w.symm x))).trans (w.apply_symm_apply x)
  · intro M hNM hMI
    have hH : H ≤ M.comap f := Subgroup.map_le_iff_le_comap.mp (hfN.symm ▸ hNM)
    have hmap := Subgroup.map_comap_eq_self hMI
    rcases order1512_seven_normalizer_le_cases h36 P (M.comap f) hH with hs | hs
    · exact Or.inl (hmap.symm.trans ((congrArg (Subgroup.map f) hs).trans hfN))
    · exact Or.inr (hmap.symm.trans ((congrArg (Subgroup.map f) hs).trans (Subgroup.map_top f)))

end Erdos1160

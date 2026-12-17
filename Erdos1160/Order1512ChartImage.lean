module

public import Erdos1160.Order1512MarkedImage
public import Erdos1160.Order1512ChartPairData

/-!
# The three marked stabilizers in the faithful order-1512 image
-/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

/-- An ambient relabeling fixing the marked point transports the marked
stabilizer, the possible images of the point, and maximality. -/
theorem order1512_relabel_marked_image {I N : Subgroup (Perm Order1512Points)}
    (hN : N = I ⊓ stabilizer (Perm Order1512Points) (none : Order1512Points))
    (htrans : ∀ x : Order1512Points, ∃ t ∈ I, t none = x)
    (hmax : ∀ M : Subgroup (Perm Order1512Points), N ≤ M → M ≤ I → M = N ∨ M = I)
    (v : Perm Order1512Points) (hv : v none = none) :
    let f := (MulAut.conj v).toMonoidHom
    N.map f = I.map f ⊓ stabilizer (Perm Order1512Points) (none : Order1512Points) ∧
      (∀ x : Order1512Points, ∃ t ∈ I.map f, t none = x) ∧
      ∀ M : Subgroup (Perm Order1512Points), N.map f ≤ M → M ≤ I.map f →
        M = N.map f ∨ M = I.map f := by
  intro f
  have hv' : v.symm none = none := by
    apply v.injective
    rw [v.apply_symm_apply, hv]
  have hf (x : Perm Order1512Points) : f x none = v (x none) := by
    change (v * x * v⁻¹) none = _
    rw [Perm.mul_apply, Perm.mul_apply, show v⁻¹ none = none from hv']
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [hN] at hg
      refine ⟨⟨g, hg.1, rfl⟩, ?_⟩
      change f g none = none
      rw [hf, show g none = none from hg.2, hv]
    · rintro ⟨⟨g, hg, rfl⟩, hx⟩
      refine ⟨g, ?_, rfl⟩
      rw [hN]
      refine ⟨hg, ?_⟩
      change f g none = none at hx
      exact v.injective ((hf g).symm.trans (hx.trans hv.symm))
  · intro x
    obtain ⟨t, ht, ht'⟩ := htrans (v.symm x)
    refine ⟨f t, ⟨t, ht, rfl⟩, ?_⟩
    rw [hf, ht', v.apply_symm_apply]
  · intro M hNM hMI
    have hf' : Function.Injective f := (MulAut.conj v).injective
    have h₁ : N ≤ M.comap f := Subgroup.map_le_iff_le_comap.mp hNM
    have h₂ : M.comap f ≤ I := by
      have hh := Subgroup.comap_mono (f := f) hMI
      rwa [Subgroup.comap_map_eq_self_of_injective hf'] at hh
    have hsurj : Function.Surjective f := (MulAut.conj v).surjective
    have hM := Subgroup.map_comap_eq_self_of_surjective hsurj M
    rcases hmax (M.comap f) h₁ h₂ with h | h
    · exact Or.inl (hM.symm.trans (congrArg (Subgroup.map f) h))
    · exact Or.inr (hM.symm.trans (congrArg (Subgroup.map f) h))

set_option maxHeartbeats 600000 in
/-- The faithful Sylow seven image has one of the three fixed marked stabilizers. -/
theorem exists_order1512_chart_image (G : FiniteGrp.{0}) (hG : Nat.card G = 1512)
    (hn : ¬ Group.IsSolvable G)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    ∃ I : Subgroup (Perm Order1512Points), Nonempty (G ≃* I) ∧
      ∃ c : Fin 3, order1512ChartStabilizer c = I ⊓ stabilizer (Perm Order1512Points) (none : Order1512Points) ∧
        (∀ x : Order1512Points, ∃ t ∈ I, t none = x) ∧
        ∀ M : Subgroup (Perm Order1512Points), order1512ChartStabilizer c ≤ M → M ≤ I →
          M = order1512ChartStabilizer c ∨ M = I := by
  obtain ⟨I, ⟨e⟩, K, hK, hthree, heven, hN, htrans, hmax⟩ :=
    exists_order1512_linearized_image G hG hn hrad
  obtain ⟨b, hb⟩ := exists_order1512_linear_chart K hK hthree heven
  let u : Perm (Fin 5) × (ZMod 7)ˣ := (b, 1)
  let v := order1512BlockLinearHom u
  let f := (MulAut.conj v).toMonoidHom
  have hcomm : Commute order1512SevenShift v :=
    Subgroup.mem_centralizer_iff.mp ((order1512BlockLinear_mem_centralizer_iff u).mpr rfl)
      order1512SevenShift (mem_zpowers _)
  have hfz : f order1512SevenShift = order1512SevenShift := by
    change MulAut.conj v order1512SevenShift = _
    rw [MulAut.conj_apply, hcomm.symm.eq, mul_inv_cancel_right]
  have hcomp : f.comp order1512BlockLinearHom =
      order1512BlockLinearHom.comp (MulAut.conj u).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    simp only [f, v, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      map_mul, map_inv]
  have hmap : (zpowers order1512SevenShift ⊔ K.map order1512BlockLinearHom).map f =
      zpowers order1512SevenShift ⊔ (K.map (MulAut.conj u).toMonoidHom).map order1512BlockLinearHom := by
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, hfz]
    simp only [Subgroup.map_map, hcomp]
  obtain ⟨hcN, hctrans, hcmax⟩ := order1512_relabel_marked_image hN htrans hmax v
    (order1512BlockLinearHom_none u)
  have hchart : ∃ c : Fin 3, order1512ChartComplement c = K.map (MulAut.conj u).toMonoidHom := by
    rcases hb with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
  obtain ⟨c, hKc⟩ := hchart
  have hc : order1512ChartStabilizer c =
      (zpowers order1512SevenShift ⊔ K.map order1512BlockLinearHom).map f := by
    rw [hmap, ← hKc, order1512ChartStabilizer]
  exact ⟨I.map f, ⟨e.trans (I.equivMapOfInjective f (MulAut.conj v).injective)⟩,
    c, hc.trans hcN, hctrans, hc.symm ▸ hcmax⟩

end Erdos1160

/-- info: 'Erdos1160.exists_order1512_chart_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order1512_chart_image

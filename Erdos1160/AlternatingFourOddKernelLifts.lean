module

public import Erdos1160.AlternatingFourOddKernelNormalizer
public import Erdos1160.NormalizerSylowTwo

/-! # Normalized Klein four and three-cycle lifts over an odd kernel -/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

/-- The Klein four subgroup lifts over an odd kernel. Any quotient element
has a lift normalizing its image, and one specified involution acts on the
kernel inside a prescribed Sylow two subgroup. -/
theorem exists_alternating_four_odd_kernel_lifts {K E : Type} [Group K] [Finite K] [Group E] [Finite E]
    (S : GroupExtension K E (alternatingGroup (Fin 4))) (hOdd : Odd (Nat.card K))
    (v : alternatingGroup.kleinFour (Fin 4)) (hv : v ^ 2 = 1) (c : alternatingGroup (Fin 4))
    (R : Sylow 2 (MulAut K)) :
    ∃ (T : GroupExtension K E (alternatingGroup (Fin 4)))
      (a : alternatingGroup.kleinFour (Fin 4) →* E) (t : E),
      (∀ x, T.rightHom (a x) = x.val) ∧ T.rightHom t = c ∧ t ∈ Subgroup.normalizer (a.range : Set E) ∧
      T.conjAct (a v) ∈ (R : Subgroup (MulAut K)) := by
  classical
  let f := S.rightHom
  let V := alternatingGroup.kleinFour (Fin 4)
  have hk : Nat.card f.ker = Nat.card K := by
    rw [show f.ker = S.rightHom.ker from rfl, ← S.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr (Equiv.ofInjective S.inl S.inl_injective)).symm
  obtain ⟨L, _, hL, hdisj, htop, _⟩ := alternating_four_klein_normalizer_of_odd_kernel f
    S.rightHom_surjective (hk.symm ▸ hOdd)
  change L.map f = V at hL
  let g : L →* V := (f.comp L.subtype).codRestrict V fun x =>
    hL ▸ Subgroup.mem_map_of_mem f x.property
  have hginj : Function.Injective g := by
    apply g.ker_eq_bot_iff.mp
    apply bot_unique
    intro x hx
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply Subgroup.disjoint_def.mp hdisj _ x.property
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
  have hgsur : Function.Surjective g := by
    intro x
    have hx : x.val ∈ L.map f := hL.symm ▸ x.property
    obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp hx
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  let e := MulEquiv.ofBijective g ⟨hginj, hgsur⟩
  let a := L.subtype.comp e.symm.toMonoidHom
  have ha (x : V) : f (a x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have hrange : a.range = L := by
    rw [show a = L.subtype.comp e.symm.toMonoidHom from rfl, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr e.symm.surjective, Subgroup.map_top, L.range_subtype]
  have hmap := congrArg (Subgroup.map f) htop
  rw [Subgroup.map_sup, Subgroup.map_ker_self, bot_sup_eq,
    Subgroup.map_top_of_surjective f S.rightHom_surjective] at hmap
  obtain ⟨t, ht, htc⟩ := Subgroup.mem_map.mp (show c ∈ (Subgroup.normalizer (L : Set E)).map f by
    rw [hmap]; exact Subgroup.mem_top _)
  let z := S.conjAct (a v)
  have hz : z ^ 2 = 1 := by
    change S.conjAct (a v) ^ 2 = 1
    rw [← map_pow, ← map_pow, hv, map_one, map_one]
  have hp : IsPGroup 2 (Subgroup.zpowers z) := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one hz)
  obtain ⟨P, hP⟩ := hp.exists_le_sylow
  obtain ⟨u, hu⟩ := exists_smul_eq (MulAut K) P R
  refine ⟨changeKernel u⁻¹ S, a, t, ha, htc, hrange.symm ▸ ht, ?_⟩
  rw [conjAct_changeKernel_eq, inv_inv]
  change MulAut.conj u z ∈ (R : Set (MulAut K))
  rw [← hu, Sylow.coe_smul]
  exact Set.smul_mem_smul_set (hP (Subgroup.mem_zpowers z))

end Erdos1160

/-- info: 'Erdos1160.exists_alternating_four_odd_kernel_lifts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_alternating_four_odd_kernel_lifts

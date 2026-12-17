module

public import Erdos1160.Order12960MaximalThreeKernel
public import Erdos1160.TernaryKleinFixedSubgroup
import Erdos1160.SmallTernaryAlternatingAction

/-! # Invariant subgroups of the ternary kernel -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order12960

local notation "A" => alternatingGroup (Fin 4)
local notation "V" => alternatingGroup.kleinFour (Fin 4)

theorem normal_four_of_trivial_klein {N : Type*} [Group N] (ρ : A →* MulAut N) (h : V ≤ ρ.ker) :
    ∃ Q : Subgroup (N ⋊[ρ] A), Q.Normal ∧ Nat.card Q = 4 := by
  let j : A →* N ⋊[ρ] A := SemidirectProduct.inr
  let Q := (V).map j
  refine ⟨Q, ⟨?_⟩, (card_map_of_injective SemidirectProduct.inr_injective).trans
    (alternatingGroup.kleinFour_card_of_card_eq_four (by simp))⟩
  rintro _ ⟨u, hu, rfl⟩ x
  let v := x.right * u * x.right⁻¹
  have hv : v ∈ V := (alternatingGroup.normal_kleinFour (by simp : Nat.card (Fin 4) = 4)).conj_mem u hu x.right
  have he := MonoidHom.mem_ker.mp (h hv)
  refine ⟨v, hv, ?_⟩
  symm
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply SemidirectProduct.ext
  · change x.left * ρ x.right 1 = 1 * ρ v x.left
    rw [map_one, mul_one, one_mul, he, MulAut.one_apply]
  · change x.right * u = v * x.right
    simp [v, mul_assoc]

theorem klein_fixed_eq_bot_of_maximal {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 12960) (H : Subgroup G) (hm : IsCoatom H) (hh : Nat.card H = 324)
    {N : Type} [CommGroup N] [Finite N] (hN : Nat.card N = 27)
    (ρ : A →* MulAut N) (e : (N ⋊[ρ] A) ≃* H) : kleinFourFixedSubgroup ρ = ⊥ := by
  apply (kleinFour_le_ker_or_fixedSubgroup_eq_bot_of_card_twenty_seven hN ρ).resolve_left
  intro h
  obtain ⟨Q, hn, h4⟩ := normal_four_of_trivial_klein ρ h
  exact no_normal_four hg H hm hh (Q.map e.toMonoidHom) (hn.map e.toMonoidHom e.surjective)
    ((card_map_of_injective e.injective).trans h4)

theorem no_small_invariant_subgroup {N : Type*} [Group N] [Finite N] (ρ : A →* MulAut N)
    (hfix : kleinFourFixedSubgroup ρ = ⊥) (W : Subgroup N) (hw : Nat.card W ∣ 9)
    (hinv : ∀ a : A, W.map (ρ a).toMonoidHom = W) : W = ⊥ := by
  let f : A →* MulAut W :=
    { toFun := fun a => ((ρ a).subgroupMap W).trans (MulEquiv.subgroupCongr (hinv a))
      map_one' := by
        ext x
        change ρ 1 (x : N) = x
        rw [map_one, MulAut.one_apply]
      map_mul' := fun a b => by
        ext x
        change ρ (a*b) (x : N) = ρ a (ρ b (x : N))
        rw [map_mul, MulAut.mul_apply] }
  have hk := kleinFour_le_ker_order_small_ternary_action hw f
  apply bot_unique
  intro x hx
  have hn : x ∈ kleinFourFixedSubgroup ρ := by
    intro a ha
    have eq := MonoidHom.mem_ker.mp (hk ha)
    exact congrArg Subtype.val (DFunLike.congr_fun eq (⟨x, hx⟩ : W))
  exact hfix ▸ hn

end Erdos1160.Order12960

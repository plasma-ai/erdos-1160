module

public import Erdos1160.OrderThreeHundredTwentyFourNormalizer
public import Erdos1160.OrderThreeHundredTwentyFourSplit

import all Erdos1160.OrderNineAlternatingAction
import Erdos1160.FrattiniAutomorphism
import Erdos1160.SmallTernaryAlternatingAction
import Erdos1160.TernaryFrattini
import Erdos1160.TernaryKleinFixedSubgroup

/-!
# The kernel action over the alternating quotient at order 324

The Klein four subgroup acts trivially on a ternary Frattini quotient
of order at most nine. In dimension three the entire kernel is
elementary abelian, and its common fixed subgroup determines the split
case.
-/

@[expose] public section

namespace Erdos1160

private theorem alternating_four_action_factors
    {G T : Type*} [Group G] [Group T] (f : G →* alternatingGroup (Fin 4))
    (hf : Function.Surjective f) (α : G →* MulAut T) (hker : f.ker ≤ α.ker) :
    ∃ ρ : alternatingGroup (Fin 4) →* MulAut T, ∀ x : G, ρ (f x) = α x := by
  let u := QuotientGroup.lift f.ker α hker
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  refine ⟨u.comp e.symm.toMonoidHom, fun x => ?_⟩
  change u (e.symm (e (QuotientGroup.mk' f.ker x))) = α x
  rw [e.symm_apply_apply]
  rfl

private theorem lifted_klein_square_eq_one
    {G : Type*} [Group G] (f : G →* alternatingGroup (Fin 4)) (Q : Subgroup G)
    (hMap : Q.map f = alternatingGroup.kleinFour (Fin 4)) (hDisjoint : Disjoint f.ker Q)
    (x : G) (hx : x ∈ Q) : x ^ 2 = 1 := by
  have hxL : f x ∈ alternatingGroup.kleinFour (Fin 4) :=
    hMap ▸ Subgroup.mem_map_of_mem f hx
  have hker : x ^ 2 ∈ f.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_pow]
    exact congrArg Subtype.val (kleinFour_sq ⟨f x, hxL⟩)
  exact Subgroup.disjoint_def.mp hDisjoint hker (Q.pow_mem hx 2)

private theorem kernel_le_centralizer_of_klein_action
    {G : Type*} [Group G] (f : G →* alternatingGroup (Fin 4)) (Q : Subgroup G)
    (hMap : Q.map f = alternatingGroup.kleinFour (Fin 4))
    (ρ : alternatingGroup (Fin 4) →* MulAut f.ker)
    (hρ : ∀ x : G, ρ (f x) = MulAut.conjNormal (H := f.ker) x)
    (hkill : alternatingGroup.kleinFour (Fin 4) ≤ ρ.ker) :
    f.ker ≤ Subgroup.centralizer (Q : Set G) := by
  intro k hk
  apply Subgroup.mem_centralizer_iff.mpr
  intro x hx
  have hxL : f x ∈ alternatingGroup.kleinFour (Fin 4) :=
    hMap ▸ Subgroup.mem_map_of_mem f hx
  have he : MulAut.conjNormal (H := f.ker) x = 1 :=
    (hρ x).symm.trans (MonoidHom.mem_ker.mp (hkill hxL))
  have hc : x * k * x⁻¹ = k :=
    congrArg (fun z : f.ker => (z : G)) (DFunLike.congr_fun he (⟨k, hk⟩ : f.ker))
  exact mul_inv_eq_iff_eq_mul.mp hc

/-- For an order-27 kernel over the alternating group at order 324,
the lifted Klein subgroup centralizes the kernel or the extension splits
over an elementary abelian kernel. -/
theorem order_three_hundred_twenty_four_klein_or_elementary_split
    {G : Type} [Group G] [Finite G] (hG : Nat.card G = 324)
    (f : G →* alternatingGroup (Fin 4)) (hf : Function.Surjective f) (hK : Nat.card f.ker = 27) :
    (∃ Q : Subgroup G, Q.Normal ∧ Nat.card Q = 4 ∧
      Nonempty (Q ≃* Multiplicative (ZMod 2 × ZMod 2))) ∨
    (∃ φ : alternatingGroup (Fin 4) →* MulAut (Multiplicative (Fin 3 → ZMod 3)),
      Nonempty (G ≃* Multiplicative (Fin 3 → ZMod 3) ⋊[φ] alternatingGroup (Fin 4))) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let K := f.ker
  let V := K ⧸ frattini K
  let β := frattiniQuotientMulAut K
  let a := MulAut.conjNormal (H := K)
  have hKp : IsPGroup 3 K := IsPGroup.of_card (n := 3) hK
  obtain ⟨Q, hQcard, hMap, hDisjoint, hSup, hInter⟩ :=
    order_three_hundred_twenty_four_klein_normalizer hG f hf hK
  have hnormal (hC : K ≤ Subgroup.centralizer (Q : Set G)) :
      ∃ Q : Subgroup G, Q.Normal ∧ Nat.card Q = 4 ∧
        Nonempty (Q ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
    obtain ⟨hn, hE⟩ := normal_klein_of_alternating_four_kernel_le_centralizer
      f Q hMap hDisjoint hSup hC
    exact ⟨Q, hn, hQcard, hE⟩
  obtain ⟨d, ⟨e⟩⟩ := frattini_ternary_coordinates hKp
  obtain ⟨hd, hE⟩ := order_twenty_seven_frattini_dimension hK e
  by_cases htop : d = 3
  · obtain ⟨eK⟩ := hE htop
    let : CommGroup K :=
      { (inferInstance : Group K) with
        mul_comm := fun x y => eK.injective (by rw [map_mul, map_mul, mul_comm]) }
    have hker : K ≤ a.ker := by
      intro x hx
      apply MonoidHom.mem_ker.mpr
      change MulAut.conjNormal (H := K) x = 1
      rw [MulAut.conjNormal_val (h := (⟨x, hx⟩ : K))]
      apply MulEquiv.ext
      intro y
      exact (Commute.all (⟨x, hx⟩ : K) y).mul_inv_cancel
    obtain ⟨ρ, hρ⟩ := alternating_four_action_factors f hf a hker
    rcases kleinFour_le_ker_or_fixedSubgroup_eq_bot_of_card_twenty_seven hK ρ with h | h
    · exact Or.inl (hnormal (kernel_le_centralizer_of_klein_action f Q hMap ρ hρ h))
    have hdis : Disjoint K (Subgroup.centralizer (Q : Set G)) := by
      apply Subgroup.disjoint_def.mpr
      intro x hx hxC
      let y : K := ⟨x, hx⟩
      have hy : y ∈ kleinFourFixedSubgroup ρ := by
        intro z hz
        obtain ⟨r, hr, rfl⟩ := Subgroup.mem_map.mp (hMap.symm ▸ hz)
        rw [hρ]
        apply Subtype.ext
        change r * x * r⁻¹ = x
        exact (show Commute r x from Subgroup.mem_centralizer_iff.mp hxC r hr).mul_inv_cancel
      have hy0 : y ∈ (⊥ : Subgroup K) := by rw [← h]; exact hy
      have hy1 : y = 1 := Subgroup.mem_bot.mp hy0
      exact congrArg (fun z : K => (z : G)) hy1
    obtain ⟨φ, ⟨w⟩⟩ := split_alternating_four_extension_of_disjoint_centralizer
      f hf Q hSup hInter hdis
    let v := SemidirectProduct.congr' (φ₁ := φ) eK (MulEquiv.refl (alternatingGroup (Fin 4)))
    exact Or.inr ⟨_, ⟨w.trans v⟩⟩
  have hV : Nat.card V = 3 ^ d := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin d → ZMod 3) = 3 ^ d
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hVd : Nat.card V ∣ 9 := by
    rw [hV]
    exact pow_dvd_pow 3 (show d ≤ 2 by omega)
  have hker : K ≤ (β.comp a).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (frattini K) y
    change frattiniQuotientMulAut K (MulAut.conjNormal (H := K) x)
      (QuotientGroup.mk z) = QuotientGroup.mk z
    rw [frattiniQuotientMulAut_apply_mk, MulAut.conjNormal_val (h := (⟨x, hx⟩ : K))]
    apply e.injective
    let u := e.toMonoidHom.comp (QuotientGroup.mk' (frattini K))
    change u ((⟨x, hx⟩ : K) * z * (⟨x, hx⟩ : K)⁻¹) = u z
    simp only [map_mul, map_inv]
    exact (Commute.all (u ⟨x, hx⟩) (u z)).mul_inv_cancel
  obtain ⟨ρ, hρ⟩ := alternating_four_action_factors f hf (β.comp a) hker
  have hL := kleinFour_le_ker_order_small_ternary_action hVd ρ
  have hpg := isPGroup_ker_frattiniQuotientMulAut K hKp
  obtain ⟨j, hj⟩ := hpg.exists_card_eq
  apply Or.inl (hnormal ?_)
  intro k hk
  apply Subgroup.mem_centralizer_iff.mpr
  intro x hx
  have hxL : f x ∈ alternatingGroup.kleinFour (Fin 4) :=
    hMap ▸ Subgroup.mem_map_of_mem f hx
  have hxker : a x ∈ β.ker := by
    apply MonoidHom.mem_ker.mpr
    change (β.comp a) x = 1
    rw [← hρ]
    exact MonoidHom.mem_ker.mp (hL hxL)
  let b : β.ker := ⟨a x, hxker⟩
  have hb2 : b ^ 2 = 1 := by
    apply Subtype.ext
    change a x ^ 2 = 1
    rw [← map_pow, lifted_klein_square_eq_one f Q hMap hDisjoint x hx, map_one]
  have h₂ : orderOf b ∣ 2 := orderOf_dvd_of_pow_eq_one hb2
  have h₃ := orderOf_dvd_natCard b
  rw [show Nat.card β.ker = 3 ^ j from hj] at h₃
  have hgcd := Nat.dvd_gcd h₂ h₃
  rw [((by decide : Nat.Coprime 2 3).pow_right j).gcd_eq_one] at hgcd
  have he : a x = 1 :=
    congrArg Subtype.val (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hgcd))
  have hc : x * k * x⁻¹ = k :=
    congrArg (fun z : K => (z : G)) (DFunLike.congr_fun he (⟨k, hk⟩ : K))
  exact mul_inv_eq_iff_eq_mul.mp hc

/--
info: 'Erdos1160.order_three_hundred_twenty_four_klein_or_elementary_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_three_hundred_twenty_four_klein_or_elementary_split

end Erdos1160

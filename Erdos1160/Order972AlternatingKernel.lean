module

public import Erdos1160.AlternatingFourOddKernelNormalizer
public import Erdos1160.OrderThreeHundredTwentyFourSplit

import all Erdos1160.OrderSeventyTwoLift
import all Erdos1160.OrderThreeHundredTwentyFourKlein
import Erdos1160.TernaryFrattini

/-!
# The order-81 kernel over the alternating quotient
-/

@[expose] public section

namespace Erdos1160

private theorem normal_three_le_center_of_alternating_quotient
    {G : Type*} [Group G] [Finite G] (f : G →* alternatingGroup (Fin 4))
    (hf : Function.Surjective f) (hK : Nat.card f.ker = 81)
    (D : Subgroup G) [D.Normal] (hD : Nat.card D = 3) : D ≤ Subgroup.center G := by
  let : IsCyclic D := isCyclic_of_prime_card hD
  let : Finite (MulAut D) := Finite.of_injective
    (fun a : MulAut D => (a : D → D)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut D) = 2 := by rw [IsCyclic.card_mulAut, hD]; decide
  let α := MulAut.conjNormal (H := D)
  have hKill : f.ker ≤ α.ker := by
    intro k hk
    have hk81 : (⟨k, hk⟩ : f.ker) ^ 81 = 1 := hK ▸ pow_card_eq_one'
    have hα81 : α k ^ 81 = 1 := by
      simpa only [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one] using
        congrArg (fun x : f.ker => α (x : G)) hk81
    have hα₂ := orderOf_dvd_natCard (α k)
    rw [hAut] at hα₂
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp
      (Nat.dvd_gcd hα₂ (orderOf_dvd_of_pow_eq_one hα81))))
  obtain ⟨ρ, hρ⟩ := alternating_four_action_factors f hf α hKill
  have hρ0 := alternating_hom_eq_one_of_card_two hAut ρ
  intro d hd
  apply Subgroup.mem_center_iff.mpr
  intro x
  have hx : α x = 1 := (hρ x).symm.trans (DFunLike.congr_fun hρ0 (f x))
  have hxd : x * d * x⁻¹ = d :=
    congrArg (fun z : D => (z : G)) (DFunLike.congr_fun hx (⟨d, hd⟩ : D))
  exact mul_inv_eq_iff_eq_mul.mp hxd

/-- At order 972, an alternating quotient with kernel of order 81 gives a
normal Klein four subgroup, an elementary abelian kernel, or a central quotient of
order 324 with the corresponding alternating quotient. -/
theorem order972_alternating_kernel_cases
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 972)
    (f : G →* alternatingGroup (Fin 4)) (hf : Function.Surjective f) (hK : Nat.card f.ker = 81) :
    (∃ Q : Subgroup G, Q.Normal ∧ Nat.card Q = 4 ∧
      Nonempty (Q ≃* Multiplicative (ZMod 2 × ZMod 2))) ∨
    Nonempty (f.ker ≃* Multiplicative (Fin 4 → ZMod 3)) ∨
    (∃ (D : Subgroup G) (_ : D.Normal), Nat.card D = 3 ∧ D ≤ Subgroup.center G ∧
      Nat.card (G ⧸ D) = 324 ∧ ∃ π : (G ⧸ D) →* alternatingGroup (Fin 4),
        Function.Surjective π ∧ Nat.card π.ker = 27) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let K := f.ker
  let V := K ⧸ frattini K
  let β := frattiniQuotientMulAut K
  let a := MulAut.conjNormal (H := K)
  have hKp : IsPGroup 3 K := IsPGroup.of_card (n := 4) hK
  obtain ⟨d, ⟨e⟩⟩ := frattini_ternary_coordinates hKp
  have hV : Nat.card V = 3 ^ d := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin d → ZMod 3) = 3 ^ d
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hdvd := (frattini K).card_quotient_dvd_card
  rw [show Nat.card (K ⧸ frattini K) = 3 ^ d from hV, show Nat.card K = 3 ^ 4 from hK] at hdvd
  have hd := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdvd
  by_cases hsmall : d ≤ 2
  · apply Or.inl
    obtain ⟨Q, hQcard, hMap, hDisjoint, hSup, _⟩ :=
      alternating_four_klein_normalizer_of_odd_kernel f hf (by rw [hK]; decide)
    have hnormal (hC : K ≤ Subgroup.centralizer (Q : Set G)) :
        ∃ Q : Subgroup G, Q.Normal ∧ Nat.card Q = 4 ∧
          Nonempty (Q ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
      obtain ⟨hn, hE⟩ := normal_klein_of_alternating_four_kernel_le_centralizer
        f Q hMap hDisjoint hSup hC
      exact ⟨Q, hn, hQcard, hE⟩
    have hVd : Nat.card V ∣ 9 := by
      rw [hV]
      exact pow_dvd_pow 3 hsmall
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
    apply hnormal ?_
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
  by_cases hlarge : d = 4
  · subst d
    let q := QuotientGroup.mk' (frattini K)
    have hq : Function.Bijective q := (Nat.bijective_iff_surjective_and_card q).mpr
      ⟨QuotientGroup.mk'_surjective _, by rw [hV]; exact hK⟩
    exact Or.inr (Or.inl ⟨(MulEquiv.ofBijective q hq).trans e⟩)
  have hd3 : d = 3 := by omega
  let D := (frattini K).map K.subtype
  let : D.Normal := inferInstance
  have hPhi := (frattini K).card_mul_index
  rw [(frattini K).index_eq_card, hV, hd3, show Nat.card K = 81 from hK] at hPhi
  have hD : Nat.card D = 3 := by
    rw [Subgroup.card_map_of_injective K.subtype_injective]
    omega
  have hDc := normal_three_le_center_of_alternating_quotient f hf hK D hD
  have hDK : D ≤ f.ker := Subgroup.map_subtype_le (frattini K)
  have hQ := D.card_mul_index
  rw [D.index_eq_card, hD, hG] at hQ
  have hQ324 : Nat.card (G ⧸ D) = 324 := by omega
  let π := QuotientGroup.lift D f hDK
  have hπ : Function.Surjective π := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨QuotientGroup.mk' D x, rfl⟩
  have hπK := Subgroup.card_ker_mul_card_range π
  rw [MonoidHom.range_eq_top.mpr hπ, Subgroup.card_top,
    alternatingGroup.card_of_card_eq_four (by simp), hQ324] at hπK
  exact Or.inr (Or.inr ⟨D, inferInstance, hD, hDc, hQ324, π, hπ, by omega⟩)

end Erdos1160

/-- info: 'Erdos1160.order972_alternating_kernel_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order972_alternating_kernel_cases

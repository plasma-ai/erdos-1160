module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

import all Erdos1160.OrderThreeHundredTwentyFourNormalizer

/-!
# Lifts of the Klein four subgroup through odd kernels
-/

@[expose] public section

namespace Erdos1160

/-- A Sylow two subgroup of the Klein four preimage maps onto the Klein
four group, and its normalizer meets the kernel only in centralizers. -/
theorem alternating_four_klein_normalizer_of_odd_kernel {G : Type*} [Group G] [Finite G]
    (f : G →* alternatingGroup (Fin 4))
    (hf : Function.Surjective f) (hOdd : Odd (Nat.card f.ker)) :
    ∃ R : Subgroup G, Nat.card R = 4 ∧ R.map f = alternatingGroup.kleinFour (Fin 4) ∧
      Disjoint f.ker R ∧ f.ker ⊔ Subgroup.normalizer (R : Set G) = ⊤ ∧
      f.ker ⊓ Subgroup.normalizer (R : Set G) = f.ker ⊓ Subgroup.centralizer (R : Set G) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := alternatingGroup.kleinFour (Fin 4)
  let H := L.comap f
  let : L.Normal := alternatingGroup.normal_kleinFour (by simp)
  let : H.Normal := inferInstance
  have hKH : f.ker ≤ H := by
    intro x hx
    change f x ∈ L
    rw [MonoidHom.mem_ker.mp hx]
    exact L.one_mem
  have hL : Nat.card L = 4 := alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  have hLi : L.index = 3 := by
    have h := L.card_mul_index
    rw [hL, alternatingGroup.card_of_card_eq_four (by simp)] at h
    omega
  have hG := Subgroup.card_ker_mul_card_range f
  rw [MonoidHom.range_eq_top.mpr hf, Subgroup.card_top,
    alternatingGroup.card_of_card_eq_four (by simp)] at hG
  have hH : Nat.card H = 4 * Nat.card f.ker := by
    have h := H.card_mul_index
    rw [L.index_comap_of_surjective hf, hLi, ← hG] at h
    omega
  let P : Sylow 2 H := Classical.choice inferInstance
  have hP : Nat.card P = 4 := (sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 2) (k := Nat.card f.ker) hH hOdd.not_two_dvd_nat).1
  let R : Subgroup G := (P : Subgroup H).map H.subtype
  have hR : Nat.card R = 4 := (Subgroup.card_map_of_injective H.subtype_injective).trans hP
  have hcop : (Nat.card f.ker).Coprime 4 := hOdd.coprime_two_right.pow_right 2
  have hKR : f.ker ⊔ R = H := by
    let K' := f.ker.subgroupOf H
    have hK' : Nat.card K' = Nat.card f.ker := Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
    have hc : K'.IsComplement' (P : Subgroup H) :=
      Subgroup.isComplement'_of_coprime (by rw [hK', hP, hH]; omega) (by simpa only [hK', hP] using hcop)
    have h := congrArg (fun S : Subgroup H => S.map H.subtype) hc.sup_eq_top
    rw [Subgroup.map_sup, show K'.map H.subtype = f.ker by
      rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hKH], Subgroup.map_top,
      Subgroup.range_subtype] at h
    exact h
  have hRmap : R.map f = L := by
    have h := congrArg (fun S : Subgroup G => S.map f) hKR
    rw [Subgroup.map_sup, Subgroup.map_ker_self, bot_sup_eq,
      show H.map f = L from Subgroup.map_comap_eq_self_of_surjective hf L] at h
    exact h
  have hDisj : Disjoint f.ker R := Subgroup.disjoint_of_coprime_natCard (by simpa only [hR] using hcop)
  have hTop : f.ker ⊔ Subgroup.normalizer (R : Set G) = ⊤ := by
    have hFrattini : Subgroup.normalizer (R : Set G) ⊔ H = ⊤ := P.normalizer_sup_eq_top
    apply top_unique
    rw [← hFrattini, ← hKR]
    exact sup_le le_sup_right (sup_le le_sup_left (Subgroup.le_normalizer.trans le_sup_right))
  exact ⟨R, hR, hRmap, hDisj, hTop, inf_normalizer_eq_inf_centralizer_of_disjoint _ _ hDisj⟩

end Erdos1160

/-- info: 'Erdos1160.alternating_four_klein_normalizer_of_odd_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.alternating_four_klein_normalizer_of_odd_kernel

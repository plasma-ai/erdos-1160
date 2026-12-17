module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Erdos1160.CoprimeCommutatorSplit
import all Erdos1160.OrderTwoHundredSixteenSylow

/-!
# The alternating quotient at order two hundred sixteen

The characteristic Sylow three subgroup of the kernel has order nine.
The preimage of the normal Klein four has a Sylow two subgroup of order
eight. Its normalizer complements the resulting commutator subgroup.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- An alternating quotient with order-18 kernel reduces the group to one
of three families according to the order of the coprime commutator. -/
theorem order_two_hundred_sixteen_alternating_cases {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 216) (f : G →* alternatingGroup (Fin 4))
    (hf : Function.Surjective f) (hKernel : Nat.card f.ker = 18) :
    (∃ R : Subgroup G, R.Normal ∧ Nat.card R = 8) ∨
      (∃ D Q : Subgroup G, Nat.card D = 3 ∧ Nat.card Q = 72 ∧
        ∃ φ : Q →* MulAut D, Nonempty (G ≃* D ⋊[φ] Q)) ∨
      (∃ D Q : Subgroup G, Nat.card D = 9 ∧ Nat.card Q = 24 ∧
        (∃ R : Subgroup Q, R.Normal ∧ Nat.card R = 8) ∧
        ∃ φ : Q →* MulAut D, Nonempty (G ≃* D ⋊[φ] Q)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨K, hKN, hK, hK_le⟩ := normal_three_power_in_normal_subgroup f.ker
    (a := 2) (k := 2) hKernel (Or.inr rfl)
  let : K.Normal := hKN
  let : IsMulCommutative K := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hK
  let L := alternatingGroup.kleinFour (Fin 4)
  let : L.Normal := alternatingGroup.normal_kleinFour (by simp)
  let H := L.comap f
  let : H.Normal := inferInstance
  have hKH : K ≤ H := by
    intro x hx
    change f x ∈ L
    rw [MonoidHom.mem_ker.mp (hK_le hx)]
    exact L.one_mem
  have hLi : L.index = 3 := by
    have hp := L.card_mul_index
    rw [show Nat.card L = 4 from alternatingGroup.kleinFour_card_of_card_eq_four (by simp),
      alternatingGroup.card_of_card_eq_four (by simp)] at hp
    omega
  have hH : Nat.card H = 72 := by
    have hp := H.card_mul_index
    rw [L.index_comap_of_surjective hf, hLi, hG] at hp
    omega
  let P : Sylow 2 H := Classical.choice inferInstance
  have hP : Nat.card P = 8 := (sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 3) (k := 9) hH (by decide)).1
  let R : Subgroup G := (P : Subgroup H).map H.subtype
  have hR : Nat.card R = 8 := (Subgroup.card_map_of_injective H.subtype_injective).trans hP
  have hKR : K ⊔ R = H := by
    let K' := K.subgroupOf H
    have hK' : Nat.card K' = 9 := (Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe hKH).toEquiv).trans hK
    have hc : K'.IsComplement' (P : Subgroup H) :=
      Subgroup.isComplement'_of_coprime (by rw [hK', hP, hH]) (by rw [hK', hP]; decide)
    have h := congrArg (fun S : Subgroup H => S.map H.subtype) hc.sup_eq_top
    rw [Subgroup.map_sup, show K'.map H.subtype = K by
      rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hKH], Subgroup.map_top,
      Subgroup.range_subtype] at h
    exact h
  let D : Subgroup G := ⁅H, K⁆
  let Q := Subgroup.normalizer (R : Set G)
  have hDQ : D.IsComplement' Q :=
    coprime_commutator_complement_normalizer K H R hKR (by rw [hK, hR]; decide)
      P.normalizer_sup_eq_top
  have hDdvd : Nat.card D ∣ 3 ^ 2 := by
    rw [← hK]
    exact Subgroup.card_dvd_of_le (Subgroup.commutator_le_right H K)
  have hD : Nat.card D = 1 ∨ Nat.card D = 3 ∨ Nat.card D = 9 := by
    obtain ⟨a, ha, hDa⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hDdvd
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha' with rfl | rfl | rfl
    · exact Or.inl hDa
    · exact Or.inr (Or.inl hDa)
    · exact Or.inr (Or.inr hDa)
  have hprod := hDQ.card_mul_card
  rw [hG] at hprod
  rcases hD with hD | hD | hD
  · have hBot : D = ⊥ := D.eq_bot_of_card_eq hD
    have hTop : Q = ⊤ := by simpa [hBot] using hDQ.sup_eq_top
    exact Or.inl ⟨R, Subgroup.normalizer_eq_top_iff.mp hTop, hR⟩
  · have hQ : Nat.card Q = 72 := by rw [hD] at hprod; omega
    exact Or.inr (Or.inl ⟨D, Q, hD, hQ, _, ⟨(SemidirectProduct.mulEquivSubgroup hDQ).symm⟩⟩)
  · have hQ : Nat.card Q = 24 := by rw [hD] at hprod; omega
    have hR' : Nat.card (R.subgroupOf Q) = 8 := (Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe R.le_normalizer).toEquiv).trans hR
    exact Or.inr (Or.inr ⟨D, Q, hD, hQ, ⟨R.subgroupOf Q, inferInstance, hR'⟩, _,
      ⟨(SemidirectProduct.mulEquivSubgroup hDQ).symm⟩⟩)

end Erdos1160

/-- info: 'Erdos1160.order_two_hundred_sixteen_alternating_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_two_hundred_sixteen_alternating_cases

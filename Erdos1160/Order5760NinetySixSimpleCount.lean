module

public import Erdos1160.Order5760ThreeLineGenerators
public import Erdos1160.Order5760ThreeLineMarks
public import Erdos1160.PrimeOrderPermutationInventory

@[expose] public section

open Subgroup Equiv

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order5760_simple_ninety_six_fives_le :
    gWith (fun G => IsSimpleGroup G ∧ Nat.card (Sylow 5 G) = 96) 5760 ≤ 5648944627190568517632000 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨s, hs⟩ : ∃ s : Perm (Fin 16), s.cycleType = Multiset.replicate 5 3 :=
    (Perm.exists_with_cycleType_iff (Fin 16)).mpr (by decide)
  let Z := zpowers s
  let A := normalizer (Z : Set (Perm (Fin 16)))
  let B := {T : Subgroup A // Nat.card T = 8}
  let X := {y : Perm (Fin 16) // orderOf y = 5}
  let I := B × A × A × X
  let model (i : I) := cls (FiniteGrp.of ↥((((Z ⊔ i.1.val.map A.subtype) ⊔
    zpowers i.2.1.val) ⊔ zpowers i.2.2.1.val) ⊔ zpowers i.2.2.2.val))
  have hcover : classesWith (fun G => IsSimpleGroup G ∧ Nat.card (Sylow 5 G) = 96) 5760 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hi, hn⟩, rfl⟩
    let : IsSimpleGroup G := hi
    let P : Sylow 5 G := default
    obtain ⟨L, H, j, hL, hH, hLH, hPH, hj, hjL, hjH⟩ := exists_order5760_normalized_three_line hG hn P s hs
    let U : Sylow 2 H := default
    have hU : Nat.card U = 8 :=
      (sylow_card_index_of_card_eq_prime_pow_mul U (a := 3) (k := 45) hH (by decide)).1
    let T := U.toSubgroup.map H.subtype
    have hT : Nat.card T = 8 := (card_map_of_injective H.subtype_injective).trans hU
    have hTH : T ≤ H := map_subtype_le U.toSubgroup
    have hjT : T.map j ≤ A := (map_mono hTH).trans hjH
    let b : B := ⟨(T.map j).subgroupOf A,
      (Nat.card_congr (subgroupOfEquivOfLe hjT).toEquiv).trans ((card_map_of_injective hj).trans hT)⟩
    have hb : b.val.map A.subtype = T.map j := map_subgroupOf_eq_of_le hjT
    have hP : Nat.card P = 5 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1152) hG (by decide)).1
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 5 (by rw [hP])
    have hz' : orderOf (z : G) = 5 := (Subgroup.orderOf_coe z).trans hz
    have hzH := hPH z.property
    obtain ⟨x, hx, y, hy, htop⟩ := order5760_three_line_generators hG L T H hL hT hH hLH hTH z hz' hzH
    let za : A := ⟨j z, hjH (mem_map_of_mem j hzH)⟩
    let xa : A := ⟨j x, hjH (mem_map_of_mem j hx)⟩
    let ya : X := ⟨j y, (orderOf_injective j hj _).trans hy⟩
    have he := congrArg (fun S : Subgroup G => S.map j) htop
    change ((((L ⊔ T) ⊔ zpowers ↑z) ⊔ zpowers x) ⊔ zpowers y).map j = (⊤ : Subgroup G).map j at he
    simp only [Subgroup.map_sup, MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, hjL, ← hb] at he
    exact ⟨(b, za, xa, ya), ((cls_eq_iff G _).mpr
      ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr he.symm)⟩).symm⟩
  obtain ⟨ha, hb⟩ := order5760_three_normalizer_marks s hs
  have hx : Nat.card X ≤ 28478346624 := by
    have h := card_prime_order_permutations_le_type_sum (d := 16) Nat.prime_five
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 5648944627190568517632000 := by
      change Nat.card (B × A × A × X) ≤ _
      rw [Nat.card_prod, Nat.card_prod, Nat.card_prod]
      exact Nat.mul_le_mul hb (Nat.mul_le_mul ha (Nat.mul_le_mul ha hx))

end Erdos1160

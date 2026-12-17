module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Transfer

/-!
# Trivial Sylow three intersections at order 360

Two distinct Sylow three subgroups in a proper subgroup force that subgroup
to have order 36. Transfer in it then produces an order-four subgroup whose
normalizer has index at most five, contrary to simplicity at order 360.
-/

@[expose] public section

open scoped IsMulCommutative

namespace Erdos1160

private theorem card_le_sixty_of_index_ge_six {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 360) {H : Subgroup G} (hH : 6 ≤ H.index) : Nat.card H ≤ 60 := by
  have h := Nat.mul_le_mul_left (Nat.card H) hH
  rw [H.card_mul_index, hG] at h
  omega

private theorem exists_normal_four_of_four_sylow_three {M : Type*} [Group M] [Finite M]
    [Fact (Nat.Prime 3)] (hM : Nat.card M = 36) (P : Sylow 3 M)
    (hcount : Nat.card (Sylow 3 M) = 4) :
    ∃ T : Subgroup M, T.Normal ∧ Nat.card T = 4 := by
  obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 2) (k := 4) hM (by decide)
  let N := Subgroup.normalizer (P : Set M)
  have hNcard : Nat.card N = 9 := by
    have h := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hcount, hM] at h
    omega
  have hPN : (P : Subgroup M) = N :=
    Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (hNcard.trans hP.symm).le
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
  have hcentral : N ≤ Subgroup.centralizer (P : Set M) := by
    rw [← hPN]
    exact Subgroup.le_centralizer (H := (P : Subgroup M))
  let T := (MonoidHom.transferSylow P hcentral).ker
  exact ⟨T, inferInstanceAs T.Normal,
    (MonoidHom.ker_transferSylow_isComplement' P hcentral).index_eq_card.symm.trans hindex⟩

private theorem no_normal_four_in_subgroup_order_thirty_six {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 360)
    (hIndex : ∀ L : Subgroup G, L ≠ ⊤ → 6 ≤ L.index)
    {M : Subgroup G} (hM : Nat.card M = 36)
    {T : Subgroup M} [T.Normal] (hT : Nat.card T = 4) : False := by
  let K := T.map M.subtype
  let N := Subgroup.normalizer (K : Set G)
  have hKM : K ≤ M := Subgroup.map_subtype_le T
  have hK : Nat.card K = 4 := (Subgroup.card_map_of_injective M.subtype_injective).trans hT
  have hMN : M ≤ N := by
    apply (Subgroup.normal_subgroupOf_iff_le_normalizer hKM).mp
    change ((T.map M.subtype).comap M.subtype).Normal
    rw [Subgroup.comap_map_eq_self_of_injective M.subtype_injective]
    infer_instance
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hKp : IsPGroup 2 K := IsPGroup.of_card (n := 2) hK
  obtain ⟨U, hKU⟩ := hKp.exists_le_sylow
  have hU : Nat.card U = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul U (a := 3) (k := 45) hG (by decide)).1
  let K' := K.subgroupOf (U : Subgroup G)
  have hK' : Nat.card K' = 4 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKU).toEquiv).trans hK
  have hK'index : K'.index = 2 := by
    have h := K'.card_mul_index
    rw [hK', hU] at h
    omega
  have hUN : (U : Subgroup G) ≤ N :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hKU).mp (Subgroup.normal_of_index_eq_two hK'index)
  have hN : N ≠ ⊤ := by
    intro he
    let : K.Normal := Subgroup.normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hk | hk
    · rw [hk, Subgroup.card_bot] at hK
      contradiction
    · rw [hk, Subgroup.card_top, hG] at hK
      contradiction
  have hdM : 36 ∣ Nat.card N := hM ▸ Subgroup.card_dvd_of_le hMN
  have hdU : 8 ∣ Nat.card N := hU ▸ Subgroup.card_dvd_of_le hUN
  have hd : 72 ∣ Nat.card N := Nat.lcm_dvd hdM hdU
  have hle := Nat.le_of_dvd Nat.card_pos hd
  have hmax := card_le_sixty_of_index_ge_six hG (hIndex N hN)
  omega

private theorem sylow_three_eq_of_le_proper_order_three_hundred_sixty {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] [Fact (Nat.Prime 3)]
    (hG : Nat.card G = 360) (hIndex : ∀ L : Subgroup G, L ≠ ⊤ → 6 ≤ L.index)
    {M : Subgroup G} (hM : M ≠ ⊤) {P Q : Sylow 3 G}
    (hPM : (P : Subgroup G) ≤ M) (hQM : (Q : Subgroup G) ≤ M) : P = Q := by
  classical
  by_contra hPQ
  let P' := P.subtype hPM
  let Q' := Q.subtype hQM
  have hne : P' ≠ Q' := fun he => hPQ (Sylow.subtype_injective he)
  have hlower : 1 < Nat.card (Sylow 3 M) := by
    by_contra! h
    let : Subsingleton (Sylow 3 M) := Finite.card_le_one_iff_subsingleton.mp h
    exact hne (Subsingleton.elim _ _)
  have hP : Nat.card P = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 40) hG (by decide)).1
  have hP' : Nat.card P' = 9 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPM).toEquiv).trans hP
  have hcardM : Nat.card M ≤ 60 := card_le_sixty_of_index_ge_six hG (hIndex M hM)
  have hmul := P'.card_mul_index
  rw [hP'] at hmul
  have hindex : P'.index ≤ 6 := by omega
  have hpos : 0 < P'.index := by
    have hMpos : 0 < Nat.card M := Nat.card_pos
    omega
  have hdiv := P'.card_dvd_index
  have hupper := (Nat.le_of_dvd hpos hdiv).trans hindex
  have hm := card_sylow_modEq_one 3 M
  change Nat.card (Sylow 3 M) % 3 = 1 at hm
  have hcount : Nat.card (Sylow 3 M) = 4 := by omega
  rw [hcount] at hdiv
  have hindex4 : P'.index = 4 := by
    obtain ⟨k, hk⟩ := hdiv
    omega
  have hM36 : Nat.card M = 36 := by rw [← hmul, hindex4]
  obtain ⟨T, hn, hT⟩ := exists_normal_four_of_four_sylow_three hM36 P' hcount
  let : T.Normal := hn
  exact no_normal_four_in_subgroup_order_thirty_six hG hIndex hM36 hT

/-- A Sylow three normalizer and any element outside it generate a simple
group of order 360 when all proper subgroups have index at least six. -/
theorem order_three_hundred_sixty_simple_sylow_three_normalizer_generates {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] [Fact (Nat.Prime 3)] (hG : Nat.card G = 360)
    (hIndex : ∀ L : Subgroup G, L ≠ ⊤ → 6 ≤ L.index) (P : Sylow 3 G) {x : G}
    (hx : x ∉ Subgroup.normalizer (P : Set G)) :
    Subgroup.closure ((Subgroup.normalizer (P : Set G) : Set G) ∪ {x}) = ⊤ := by
  let N := Subgroup.normalizer (P : Set G)
  let M := Subgroup.closure ((N : Set G) ∪ {x})
  by_contra hM
  have hPM : (P : Subgroup G) ≤ M :=
    Subgroup.le_normalizer.trans (fun y hy => Subgroup.subset_closure (Or.inl hy))
  have hxM : x ∈ M := Subgroup.subset_closure (Or.inr rfl)
  exact hx (Sylow.smul_eq_iff_mem_normalizer.mp
    (sylow_three_eq_of_le_proper_order_three_hundred_sixty hG hIndex hM
      (Sylow.smul_le hPM ⟨x, hxM⟩) hPM))

/-- Distinct Sylow three subgroups of a simple group of order 360 intersect
trivially when its proper subgroups have index at least six. -/
theorem order_three_hundred_sixty_simple_sylow_three_ti {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 3)] (hG : Nat.card G = 360)
    (hIndex : ∀ L : Subgroup G, L ≠ ⊤ → 6 ≤ L.index)
    {P Q : Sylow 3 G} {x : G} (hx : x ≠ 1) (hp : x ∈ P) (hq : x ∈ Q) : P = Q := by
  let D := (P : Subgroup G) ⊓ (Q : Subgroup G)
  let N := Subgroup.normalizer (D : Set G)
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 40) hG (by decide)).1
  have hQ := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 40) hG (by decide)).1
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
  let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ
  have hDP : D ≤ Subgroup.centralizer (P : Set G) :=
    inf_le_left.trans (Subgroup.le_centralizer (H := (P : Subgroup G)))
  have hDQ : D ≤ Subgroup.centralizer (Q : Set G) :=
    inf_le_right.trans (Subgroup.le_centralizer (H := (Q : Subgroup G)))
  have hPN : (P : Subgroup G) ≤ N :=
    (Subgroup.le_centralizer_iff.mp hDP).trans (Subgroup.centralizer_le_normalizer _)
  have hQN : (Q : Subgroup G) ≤ N :=
    (Subgroup.le_centralizer_iff.mp hDQ).trans (Subgroup.centralizer_le_normalizer _)
  have hN : N ≠ ⊤ := by
    intro he
    let : D.Normal := Subgroup.normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D with hd | hd
    · have hmem : x ∈ D := ⟨hp, hq⟩
      rw [hd, Subgroup.mem_bot] at hmem
      exact hx hmem
    · have hle : Nat.card D ≤ Nat.card P := Subgroup.card_le_of_le inf_le_left
      rw [hd, Subgroup.card_top, hG, hP] at hle
      omega
  exact sylow_three_eq_of_le_proper_order_three_hundred_sixty hG hIndex hN hPN hQN

end Erdos1160

/-- info: 'Erdos1160.order_three_hundred_sixty_simple_sylow_three_ti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_hundred_sixty_simple_sylow_three_ti

/-- info: 'Erdos1160.order_three_hundred_sixty_simple_sylow_three_normalizer_generates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_hundred_sixty_simple_sylow_three_normalizer_generates

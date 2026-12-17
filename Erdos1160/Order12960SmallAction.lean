module

public import Erdos1160.Order6480SylowMarks
import all Erdos1160.SimplePrimeGenerationRank

/-! # The small permutation actions at order 12960 -/

@[expose] public section

open Subgroup Equiv Finset Erdos1160.SeedThirteen

namespace Erdos1160.Order12960

/-- The simple groups admitting a faithful action on at most twenty points. -/
def HasSmallAction (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ ∃ f : G →* Perm (Fin 20), Function.Injective f

private theorem index_factorial {G : FiniteGrp.{0}} [IsSimpleGroup G] (hG : Nat.card G = 12960)
    (H : Subgroup G) (hH : H ≠ ⊤) : 12960 ∣ H.index.factorial := by
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hd := card_core_quotient_dvd_factorial H
  rwa [← index_eq_card, hc, index_bot, hG] at hd

set_option maxRecDepth 8192 in
private theorem small_action_of_proper_join {G : FiniteGrp.{0}} [IsSimpleGroup G]
    (hG : Nat.card G = 12960) [Fact (Nat.Prime 3)] (P : Sylow 3 G) (hp : Nat.card P = 81)
    (H : Subgroup G) (hPH : P.toSubgroup ≤ H) (h405 : 405 ∣ Nat.card H) (hH : H ≠ ⊤) :
    ∃ f : G →* Perm (Fin 16), Function.Injective f := by
  obtain ⟨k, hk⟩ := h405
  have hd : H.index ∣ 32 := by
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 405) ?_⟩
    calc
      405 * 32 = Nat.card H * H.index := (H.card_mul_index.trans hG).symm
      _ = 405 * (H.index * k) := by rw [hk]; ac_rfl
  have htest : ∀ d ∈ (32 : ℕ).divisors, 12960 ∣ d.factorial → d = 16 ∨ d = 32 := by decide +kernel
  rcases htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (index_factorial hG H hH) with hi | hi
  · exact exists_embedding_of_simple_subgroup_index H hH hi
  have hcard := H.card_mul_index
  rw [hG, hi] at hcard
  have hcard : Nat.card H = 405 := by omega
  let Q := P.subtype hPH
  have hQ : Nat.card Q = 81 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hp
  have hmul := Q.toSubgroup.card_mul_index
  rw [hQ, hcard] at hmul
  have he : Q.index = 5 := by omega
  have hone : ∀ d ∈ (5 : ℕ).divisors, d ≡ 1 [MOD 3] → d = 1 := by decide +kernel
  have hcount := hone _ (Nat.mem_divisors.mpr ⟨he ▸ Q.card_dvd_index, by decide⟩) (card_sylow_modEq_one 3 H)
  let : Subsingleton (Sylow 3 H) := Finite.card_le_one_iff_subsingleton.mp hcount.le
  let N := normalizer (P : Set G)
  have hHN : H ≤ N := (normal_subgroupOf_iff_le_normalizer hPH).mp Q.normal_of_subsingleton
  have hN : N ≠ ⊤ := by
    intro ht
    let : (P : Subgroup G).Normal := normalizer_eq_top_iff.mp ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | hb
    · simp [hb] at hp
    · simp [hb, hG] at hp
  have htest : ∀ d ∈ (32 : ℕ).divisors, d ≡ 1 [MOD 3] → 12960 ∣ d.factorial → d = 16 := by decide +kernel
  have hnd : N.index ∣ 32 := (index_dvd_of_le hHN).trans hd
  have hnmod : N.index ≡ 1 [MOD 3] := P.card_eq_index_normalizer ▸ card_sylow_modEq_one 3 G
  have hn := htest _ (Nat.mem_divisors.mpr ⟨hnd, by decide⟩) hnmod (index_factorial hG N hN)
  exact exists_embedding_of_simple_subgroup_index N hN hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem small_action_count :
    gWith HasSmallAction 12960 ≤ 65601161591939568337526784 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let X (d : ℕ) := {z : Perm (Fin d) // orderOf z = 5}
  let I := (order6480Marks 20 × X 20) ⊕ (order6480Marks 16 × X 16 × X 16)
  let model (t : I) := match t with
    | Sum.inl (b, x) => cls (FiniteGrp.of ↥(order6480Mark b ⊔ zpowers x.val))
    | Sum.inr (b, x, y) => cls (FiniteGrp.of ↥((order6480Mark b ⊔ zpowers x.val) ⊔ zpowers y.val))
  have hcover : classesWith HasSmallAction 12960 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hi, ha⟩, rfl⟩
    let : IsSimpleGroup G := hi
    let P : Sylow 3 G := default
    have hp : Nat.card P = 81 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 160) hG (by decide)).1
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (hG ▸ (by decide : 5 ∣ 12960))
    let K := P.toSubgroup ⊔ zpowers x
    by_cases htop : K = ⊤
    · obtain ⟨j, hj, b, hb⟩ := exists_order6480_mark P hp (ha)
      let z : X 20 := ⟨j x, (orderOf_injective j hj _).trans hx⟩
      have he := congrArg (fun T : Subgroup G => T.map j) htop
      change (P.toSubgroup ⊔ zpowers x).map j = (⊤ : Subgroup G).map j at he
      rw [Subgroup.map_sup, MonoidHom.map_zpowers, hb, ← MonoidHom.range_eq_map] at he
      exact ⟨Sum.inl (b, z), ((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr he.symm)⟩).symm⟩
    · have hP : 81 ∣ Nat.card K := hp ▸ card_dvd_of_le (show P.toSubgroup ≤ K from le_sup_left)
      have hxK : 5 ∣ Nat.card K := hx ▸ K.orderOf_dvd_natCard ((show zpowers x ≤ K from le_sup_right) (mem_zpowers x))
      have hd := (by decide : Nat.Coprime 81 5).mul_dvd_of_dvd_of_dvd hP hxK
      have h405 := Nat.le_of_dvd Nat.card_pos hd
      have hemb := small_action_of_proper_join hG P hp K le_sup_left hd htop
      obtain ⟨j, hj, b, hb⟩ := exists_order6480_mark P hp hemb
      obtain ⟨y, hy, hn⟩ := prime_order_outside Nat.prime_five x hx K htop
      let L := K ⊔ zpowers y
      have hL : L = ⊤ := by
        by_contra hne
        have hlow := (Nat.mul_le_mul_right 5 h405).trans (card_mul_prime_le_of_adjoin Nat.prime_five
          (show K ≤ L from le_sup_left) hy hn ((show zpowers y ≤ L from le_sup_right) (mem_zpowers y)))
        have hidx := (Nat.mul_le_mul_right L.index hlow).trans_eq (L.card_mul_index.trans hG)
        have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal L.normalCore).resolve_right
          (fun he => hne (top_le_iff.mp (he ▸ L.normalCore_le)))
        have hd := card_core_quotient_dvd_factorial L
        rw [← index_eq_card, hc, index_bot, hG] at hd
        exact (by decide : ¬ 12960 ∣ Nat.factorial 6) (hd.trans (Nat.factorial_dvd_factorial (by omega)))
      let z : X 16 := ⟨j x, (orderOf_injective j hj _).trans hx⟩
      let v : X 16 := ⟨j y, (orderOf_injective j hj _).trans hy⟩
      have he := congrArg (fun T : Subgroup G => T.map j) hL
      change ((P.toSubgroup ⊔ zpowers x) ⊔ zpowers y).map j = (⊤ : Subgroup G).map j at he
      rw [Subgroup.map_sup, Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers, hb, ← MonoidHom.range_eq_map] at he
      exact ⟨Sum.inr (b, z, v), ((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr he.symm)⟩).symm⟩
  have h16 : Nat.card (X 16) ≤ 28478346624 := by
    have h := card_prime_order_permutations_le_type_sum (d := 16) Nat.prime_five
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  have h20 : Nat.card (X 20) ≤ 189239120970624 := by
    have h := card_prime_order_permutations_le_type_sum (d := 20) Nat.prime_five
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ _ := by
      change Nat.card ((order6480Marks 20 × X 20) ⊕ (order6480Marks 16 × X 16 × X 16)) ≤ _
      rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod]
      exact (Nat.add_le_add (Nat.mul_le_mul order6480_mark_bounds.2 h20)
        (Nat.mul_le_mul order6480_mark_bounds.1 (Nat.mul_le_mul h16 h16))).trans_eq (by decide)

end Erdos1160.Order12960

/-- info: 'Erdos1160.Order12960.small_action_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12960.small_action_count

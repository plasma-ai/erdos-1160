module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Subgroup.Simple
import all Erdos1160.OrderThreeHundredSixtySimpleSylowThree

/-!
# Shared three-subgroups in a simple group of order 756

A centralizer of order 36 with four Sylow three subgroups has a normal
Sylow two subgroup. The normalizer of that Sylow two subgroup recovers the
centralizer, whose center determines its subgroup of order three.
-/

@[expose] public section

namespace Erdos1160

private theorem central_order_three_eq_of_four_sylow_three {M : Type*} [Group M] [Finite M]
    [Fact (Nat.Prime 3)] (hM : Nat.card M = 36) (hc : Nat.card (Sylow 3 M) = 4)
    {A B : Subgroup M} (hA : A ≤ Subgroup.center M) (hB : B ≤ Subgroup.center M)
    (hAc : Nat.card A = 3) (hBc : Nat.card B = 3) : A = B := by
  classical
  let P : Sylow 3 M := default
  have hP : Nat.card P = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 4) hM (by decide)).1
  let : A.Normal := Subgroup.normal_of_le_center hA
  let : B.Normal := Subgroup.normal_of_le_center hB
  have hAP : A ≤ (P : Subgroup M) := (IsPGroup.of_card (n := 1)
    (show Nat.card A = 3 ^ 1 from hAc)).le_sylow_of_normal P
  have hBP : B ≤ (P : Subgroup M) := (IsPGroup.of_card (n := 1)
    (show Nat.card B = 3 ^ 1 from hBc)).le_sylow_of_normal P
  let C := A ⊔ B
  have hCP : C ≤ (P : Subgroup M) := sup_le hAP hBP
  have hd : Nat.card C ∣ 9 := hP ▸ Subgroup.card_dvd_of_le hCP
  have hCd : 3 ∣ Nat.card C := hAc ▸ Subgroup.card_dvd_of_le (show A ≤ C from le_sup_left)
  have htest : ∀ c : Fin 10, (c : ℕ) ∣ 9 → 3 ∣ (c : ℕ) → (c : ℕ) = 3 ∨ (c : ℕ) = 9 := by
    decide +kernel
  have hcase : Nat.card C = 3 ∨ Nat.card C = 9 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hCd
  rcases hcase with hC | hC
  · exact (Subgroup.eq_of_le_of_card_ge (show A ≤ C from le_sup_left) (hC.trans hAc.symm).le).trans
      (Subgroup.eq_of_le_of_card_ge (show B ≤ C from le_sup_right) (hC.trans hBc.symm).le).symm
  · have hEq : C = (P : Subgroup M) :=
      Subgroup.eq_of_le_of_card_ge hCP (hP.trans hC.symm).le
    have hPcenter : (P : Subgroup M) ≤ Subgroup.center M := hEq ▸ sup_le hA hB
    let : (P : Subgroup M).Normal := Subgroup.normal_of_le_center hPcenter
    let : Unique (Sylow 3 M) := P.unique_of_normal inferInstance
    exact ((by decide : (1 : ℕ) ≠ 4) ((Nat.card_unique (α := Sylow 3 M)).symm.trans hc)).elim

private theorem order756_exists_sylow_two_normalizer_eq_of_order36 {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 2)] [Fact (Nat.Prime 3)]
    (hG : Nat.card G = 756) (hIndex : ∀ L : Subgroup G, L ≠ ⊤ → 8 ≤ L.index)
    (M : Subgroup G) (hM : Nat.card M = 36) (hc : Nat.card (Sylow 3 M) = 4) :
    ∃ P : Sylow 2 G, Subgroup.normalizer (P : Set G) = M := by
  obtain ⟨T, hTnorm, hT⟩ := exists_normal_four_of_four_sylow_three hM (default : Sylow 3 M) hc
  let : T.Normal := hTnorm
  let U := T.map M.subtype
  have hUM : U ≤ M := Subgroup.map_subtype_le T
  have hU : Nat.card U = 4 := (Subgroup.card_map_of_injective M.subtype_injective).trans hT
  let P : Sylow 2 G := Sylow.ofCard U (by rw [hU, hG]; decide +kernel)
  let N := Subgroup.normalizer (U : Set G)
  have hMN : M ≤ N := by
    apply (Subgroup.normal_subgroupOf_iff_le_normalizer hUM).mp
    change ((T.map M.subtype).comap M.subtype).Normal
    rw [Subgroup.comap_map_eq_self_of_injective M.subtype_injective]
    infer_instance
  have hproper : N ≠ ⊤ := by
    intro h
    let : U.Normal := Subgroup.normalizer_eq_top_iff.mp h
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal U with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hU
      omega
    · rw [htop, Subgroup.card_top, hG] at hU
      omega
  have hupper : Nat.card N ≤ 94 := by
    have h := Nat.mul_le_mul_left (Nat.card N) (hIndex N hproper)
    rw [N.card_mul_index, hG] at h
    omega
  have hNd : Nat.card N ∣ 756 := hG ▸ N.card_subgroup_dvd_card
  have h36 : 36 ∣ Nat.card N := hM ▸ Subgroup.card_dvd_of_le hMN
  have htest : ∀ n : Fin 95, (n : ℕ) ∣ 756 → 36 ∣ (n : ℕ) → (n : ℕ) = 36 := by
    decide +kernel
  have hN : Nat.card N = 36 := htest ⟨_, Nat.lt_succ_of_le hupper⟩ hNd h36
  exact ⟨P, (Subgroup.eq_of_le_of_card_ge hMN (hN.trans hM.symm).le).symm⟩

/-- At most 21 subgroups of order three have centralizer of order 36 with
four Sylow three subgroups in a simple group of order 756. -/
theorem order756_shared_three_subgroups_card_le {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 756) (hIndex : ∀ L : Subgroup G, L ≠ ⊤ → 8 ≤ L.index)
    (S : Set (Subgroup G))
    (hS : ∀ R ∈ S, Nat.card R = 3 ∧
      Nat.card (Subgroup.centralizer (R : Set G)) = 36 ∧
      Nat.card (Sylow 3 (Subgroup.centralizer (R : Set G))) = 4) :
    Nat.card S ≤ 21 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let M (R : S) := Subgroup.centralizer ((R.1 : Subgroup G) : Set G)
  have hM (R : S) : Nat.card (M R) = 36 := (hS R.1 R.2).2.1
  have hM3 (R : S) : Nat.card (Sylow 3 (M R)) = 4 := (hS R.1 R.2).2.2
  have hR3 (R : S) : Nat.card (R.1 : Subgroup G) = 3 := (hS R.1 R.2).1
  let P (R : S) := Classical.choose
    (order756_exists_sylow_two_normalizer_eq_of_order36 hG hIndex (M R) (hM R) (hM3 R))
  have hP (R : S) : Subgroup.normalizer (P R : Set G) = M R :=
    Classical.choose_spec
      (order756_exists_sylow_two_normalizer_eq_of_order36 hG hIndex (M R) (hM R) (hM3 R))
  have hle (R : S) : R.1 ≤ M R := by
    let : IsCyclic (R.1 : Subgroup G) := isCyclic_of_prime_card (hR3 R)
    let : CommGroup (R.1 : Subgroup G) := IsCyclic.commGroup
    exact Subgroup.le_centralizer (H := R.1)
  have hcentral (R : S) : R.1.subgroupOf (M R) ≤ Subgroup.center (M R) := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    exact (Subgroup.mem_centralizer_iff.mp y.property (x : G) hx).symm
  have hinj : Function.Injective P := by
    intro R T h
    apply Subtype.ext
    have heq : M R = M T := (hP R).symm.trans
      ((congrArg (fun Q : Sylow 2 G => Subgroup.normalizer (Q : Set G)) h).trans (hP T))
    have hTR : T.1 ≤ M R := heq.symm ▸ hle T
    have hTc : T.1.subgroupOf (M R) ≤ Subgroup.center (M R) := heq.symm ▸ hcentral T
    have hRc : Nat.card (R.1.subgroupOf (M R)) = 3 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hle R)).toEquiv).trans (hR3 R)
    have hTC : Nat.card (T.1.subgroupOf (M R)) = 3 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hTR).toEquiv).trans (hR3 T)
    have he := central_order_three_eq_of_four_sylow_three (hM R) (hM3 R) (hcentral R) hTc hRc hTC
    have hmap := congrArg (Subgroup.map (M R).subtype) he
    rwa [Subgroup.map_subgroupOf_eq_of_le (hle R), Subgroup.map_subgroupOf_eq_of_le hTR] at hmap
  by_cases h : Nonempty S
  · let R := Classical.choice h
    have hindex : (M R).index = 21 := by
      rw [(M R).index_eq_card_div, hG, hM R]
    have htwo : Nat.card (Sylow 2 G) = 21 :=
      (P R).card_eq_index_normalizer.trans ((congrArg Subgroup.index (hP R)).trans hindex)
    exact (Nat.card_le_card_of_injective P hinj).trans_eq htwo
  · let : IsEmpty S := not_nonempty_iff.mp h
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

end Erdos1160

/-- info: 'Erdos1160.order756_shared_three_subgroups_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order756_shared_three_subgroups_card_le

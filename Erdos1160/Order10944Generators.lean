module

public import Erdos1160.CrossSylowAction
import all Erdos1160.Order3444Solvable
import Erdos1160.Order7488SylowThirteen

public section

open Subgroup
open scoped IsMulCommutative
namespace Erdos1160.Order10944

local instance order10944GeneratorsPrime19 : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance order10944GeneratorsPrime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem le_normalizer_of_proper (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 10944) (P : Sylow 19 G) (hP : Nat.card P = 19)
    (H : Subgroup G) (hne : H ≠ ⊤) (hPH : P.toSubgroup ≤ H) : H ≤ normalizer (P : Set G) := by
  let Q := P.subtype hPH
  have hQ : Nat.card Q = 19 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hi := Q.toSubgroup.card_mul_index
  have htot := H.card_mul_index
  rw [hQ] at hi
  rw [← hi, hG, mul_assoc] at htot
  have hmul : Q.index * H.index = 576 := by omega
  have hd := Q.card_dvd_index.trans (show Q.index ∣ 576 from ⟨H.index, hmul.symm⟩)
  have ht : ∀ d ∈ (576 : ℕ).divisors, d ≡ 1 [MOD 19] → d = 1 ∨ d = 96 := by decide +kernel
  rcases ht _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 19 H) with h | h
  · let : Subsingleton (Sylow 19 H) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hPH).mp Q.normal_of_subsingleton
  · have h96 : 96 ∣ Q.index := h ▸ Q.card_dvd_index
    have hle : 96 ≤ Q.index := Nat.le_of_dvd (Nat.pos_of_ne_zero Q.toSubgroup.index_ne_zero_of_finite) h96
    have hs := Nat.mul_le_mul_right H.index hle
    rw [hmul] at hs
    have hcore : H.normalCore = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
        (fun he => hne (top_le_iff.mp (he ▸ H.normalCore_le)))
    let f := MulAction.toPermHom G (G ⧸ H)
    have hf : Function.Injective f :=
      (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hcore)
    have hfac := card_dvd_of_injective f hf
    rw [hG, Nat.card_perm, ← H.index_eq_card] at hfac
    exact ((by decide : ¬ 10944 ∣ Nat.factorial 6) (hfac.trans (Nat.factorial_dvd_factorial (by omega)))).elim

/-- A Sylow three subgroup supplies a generator commuting with its intersection with the nineteen normalizer. -/
theorem exists_marks (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 10944)
    (hns : ¬ Group.IsSolvable G) (P : Sylow 19 G) :
    Nat.card P = 19 ∧ ∃ u t : G, orderOf u = 3 ∧ u ∈ normalizer (P : Set G) ∧
      t ∈ centralizer ({u} : Set G) ∧ P.toSubgroup ⊔ zpowers t = ⊤ := by
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 576) hG (by decide)
  have hr : Nat.card (Sylow 19 G) = 96 := forced_prime_sylow_count hns P hP hi (by decide +kernel)
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 114 := by
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hr, hG] at h
    change Nat.card (normalizer (P : Set G)) = 114
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (by rw [hN]; decide)
  have hu' : orderOf (u : G) = 3 := (Subgroup.orderOf_coe u).trans hu
  have hU : Nat.card (zpowers (u : G)) = 3 ^ 1 := (Nat.card_zpowers _).trans hu'
  obtain ⟨Q, hQ⟩ := (IsPGroup.of_card hU).exists_le_sylow
  have h9 : Nat.card Q = 3 ^ 2 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 1216) hG (by decide)).1
  have hnot : ¬ Q.toSubgroup ≤ N := by
    intro h
    have hd := card_dvd_of_le h
    rw [h9, hN] at hd
    exact (by decide : ¬ 3 ^ 2 ∣ 114) hd
  obtain ⟨t, ht, htn⟩ := Set.not_subset.mp hnot
  let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq h9
  have huQ := hQ (mem_zpowers (u : G))
  refine ⟨hP, u, t, hu', u.property, mem_centralizer_singleton_iff.mpr ?_, ?_⟩
  · exact congrArg Subtype.val (mul_comm (⟨t, ht⟩ : Q) (⟨u, huQ⟩ : Q))
  · by_contra hn
    exact htn (le_normalizer_of_proper G hG P hP _ hn le_sup_left
      ((show zpowers t ≤ _ from le_sup_right) (mem_zpowers t)))

end Erdos1160.Order10944

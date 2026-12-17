module

public import Erdos1160.Order2880SimpleAutomorphisms
public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import Erdos1160.Order2880Simple
import all Erdos1160.Order1440
import all Erdos1160.Order1440NonsolvableCount
import all Erdos1160.Order720SimpleChart
import Erdos1160.Order3960SimpleDivisors
import Erdos1160.SolvableNormalAbelian
import Erdos1160.SingleSimpleSixtyRadicalFree
import Erdos1160.FifteenRadicalFree
import Erdos1160.FiniteOddNonsolvableCounts

/-! # Simple socle factors and radical quotients at order 2880 -/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

theorem card_cases_of_simple_dvd_2880 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hd : Nat.card G ∣ 2880) :
    Nat.card G ∈ ({60, 360, 720} : Finset ℕ) := by
  have hrad (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ := by
    let : N.Normal := hn
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_right fun ht => ?_
    let : Group.IsSolvable (⊤ : Subgroup G) := ht ▸ hs
    exact hns (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := G)).toMonoidHom)
      (Subgroup.topEquiv (G := G)).surjective)
  have test : ∀ n ∈ (2880 : ℕ).divisors,
      n ∣ 1440 ∨ n.primeFactors.card ≤ 2 ∨ n = 960 ∨ n = 2880 := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h
  · rcases order1440_terminal_order_of_radical_free G h hns hrad with h | h | h | h | h
    · simp [h]
    · have hh := card_cases_of_simple_dvd_3960 G hns (by rw [h]; decide)
      rw [h] at hh
      exact ((by decide : 120 ∉ ({60, 360, 660, 1320, 3960} : Finset ℕ)) hh).elim
    · simp [h]
    · simp [h]
    · exact (order1440_not_simple_of_radical_free h hrad).elim
  · exact (hns (isSolvable_of_primeFactors_card_le_two G h)).elim
  · rcases nonempty_mulEquiv_alternating_or_symmetric_five_of_card_two_pow_mul_fifteen
        (a := 6) h hns hrad with e | e
    · have he := Nat.card_congr (Classical.choice e).toEquiv
      rw [h, nat_card_alternatingGroup, Nat.card_fin] at he
      norm_num at he
    · have he := Nat.card_congr (Classical.choice e).toEquiv
      rw [h, Nat.card_perm, Nat.card_fin] at he
      norm_num at he
  · exact (order2880_not_simple h hns).elim

private theorem false_of_order2880_radical_free (G : FiniteGrp.{0}) (hG : Nat.card G = 2880)
    (hrad : solvableRadical G = ⊥) : False := by
  classical
  have hdiv : Nat.card G ∣ 2880 := hG.dvd
  have hnon : 1 < Nat.card G := by rw [hG]; decide
  have hbot (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ :=
    le_bot_iff.mp (hrad ▸ @le_solvableRadical G _ _ N hn hs)
  obtain ⟨k, s, hz, _, _, hprod, F, hF, _, ⟨e⟩⟩ := exists_nonabelian_simple_socle_profile G hbot
  have horder (i : Fin k) : Nat.card (F i) ∈ ({60, 360, 720} : Finset ℕ) := by
    obtain ⟨hc, hi, hna⟩ := hF i
    have hns : ¬ Group.IsSolvable (F i) := by
      intro hs
      let : IsSimpleGroup (F i) := hi
      let : Group.IsSolvable (F i) := hs
      obtain ⟨A, hAn, hAb, hAc⟩ := exists_nontrivial_normal_abelian (G := F i)
      let : A.Normal := hAn
      have ht := (IsSimpleGroup.eq_bot_or_eq_top_of_normal A).resolve_left hAb
      subst A
      apply hna
      exact ⟨⟨fun x y => congrArg Subtype.val (hAc.is_comm.comm (⟨x, trivial⟩ : (⊤ : Subgroup (F i))) ⟨y, trivial⟩)⟩⟩
    exact @card_cases_of_simple_dvd_2880 (F i) hi hns
      (hc ▸ (dvd_prod_of_mem s (mem_univ i)).trans (hprod.trans hdiv))
  have hs (i : Fin k) : 60 ∣ s i := by
    rw [← (hF i).1]
    have hh := horder i
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with h | h | h
    all_goals exact h.symm ▸ (by decide)
  have hp : 60 ^ k ∣ Nat.card G := by
    have h := prod_dvd_prod_of_dvd (s := univ) (fun _ : Fin k => 60) s (fun i _ => hs i)
    simpa only [prod_const, card_univ, Fintype.card_fin] using h.trans hprod
  have hk : k = 1 := by
    have hk0 : k ≠ 0 := fun he => (by omega : Nat.card G ≠ 1) (hz.mp he)
    by_contra h
    have h2 : 60 ^ 2 ∣ 2880 := (pow_dvd_pow 60 (show 2 ≤ k by omega)).trans (hp.trans hdiv)
    exact (by decide : ¬ 60 ^ 2 ∣ 2880) h2
  subst k
  have eS : socle G ≃* F 0 := e.trans (MulEquiv.piUnique _)
  let f := (MulAut.congr eS).toMonoidHom.comp (MulAut.conjNormal (H := socle G))
  have hf := (MulAut.congr eS).injective.comp (socle_conjugation_injective_of_radical_free hbot)
  let : IsSimpleGroup (F 0) := (hF 0).2.1
  have ho := horder 0
  simp only [mem_insert, mem_singleton] at ho
  have hd : 2880 ∣ Nat.card (MulAut (F 0)) := hG ▸ Subgroup.card_dvd_of_injective f hf
  rcases ho with h | h | h
  · exact (by decide : ¬ 2880 ∣ 720) (hd.trans (card_mulAut_dvd_720_of_simple_sixty h))
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have haut := card_mulAut_dvd_4320_of_ten_sylow_three (order_three_hundred_sixty_simple_card_sylow_three h)
      (fun P => (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 40) h (by decide)).1)
      (fun hx hp hq => order_three_hundred_sixty_simple_sylow_three_ti h
        (order_three_hundred_sixty_simple_index_ge_six h) hx hp hq)
    exact (by decide : ¬ 2880 ∣ 4320) (hd.trans haut)
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have haut := card_mulAut_dvd_4320_of_ten_sylow_three (simple_order720_card_sylow_three h)
      (fun P => (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 80) h (by decide)).1)
      (fun hx hp hq => simple_order720_sylow_three_ti h hx hp hq)
    exact (by decide : ¬ 2880 ∣ 4320) (hd.trans haut)

theorem order2880_radical_quotient_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 2880)
    (hn : ¬ Group.IsSolvable G) :
    HasSolvableRadicalQuotientOrder 60 G ∨ HasSolvableRadicalQuotientOrder 120 G ∨
    HasSolvableRadicalQuotientOrder 360 G ∨ HasSolvableRadicalQuotientOrder 720 G ∨
    HasSolvableRadicalQuotientOrder 1440 G := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hd : Nat.card Q ∣ 2880 := hG ▸ R.card_quotient_dvd_card
  have hns : ¬ Group.IsSolvable Q := by
    intro h
    let : Group.IsSolvable (G ⧸ R) := h
    exact hn (Group.isSolvable_of_subgroup_quotient R)
  have hrad : ∀ N : Subgroup Q, N.Normal → Group.IsSolvable N → N = ⊥ :=
    quotient_solvableRadical_no_solvable_normal_subgroup G
  have test : ∀ n ∈ (2880 : ℕ).divisors,
      n ∣ 1440 ∨ n.primeFactors.card ≤ 2 ∨ n = 960 ∨ n = 2880 := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h
  · exact order1440_terminal_order_of_radical_free Q h hns hrad
  · exact (hns (isSolvable_of_primeFactors_card_le_two Q h)).elim
  · rcases nonempty_mulEquiv_alternating_or_symmetric_five_of_card_two_pow_mul_fifteen
        (a := 6) h hns hrad with e | e
    · left
      change Nat.card Q = 60
      rw [Nat.card_congr (Classical.choice e).toEquiv, nat_card_alternatingGroup, Nat.card_fin]
      decide
    · right
      left
      change Nat.card Q = 120
      rw [Nat.card_congr (Classical.choice e).toEquiv, Nat.card_perm, Nat.card_fin]
      decide
  · exact (false_of_order2880_radical_free Q h
      (hrad _ (solvableRadical_normal (G ⧸ R)) (solvableRadical_isSolvable (G ⧸ R)))).elim

end Erdos1160

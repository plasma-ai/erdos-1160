module

public import Erdos1160.Order7200LineFlags
import all Erdos1160.SmallProperSylowFiveSquare

@[expose] public section

open Finset Subgroup Equiv

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem action_degrees_of_simple_order7200_le_sixteen (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 7200) :
    ∃ d ∈ [12, 16].toFinset, ∃ f : G →* Perm (Fin d), Function.Injective f := by
  let m : ℕ := 288
  have hn : 7200 = 25 * m := rfl
  have hm : ¬ 5 ∣ m := by decide
  have hm1 : 1 < m := by decide
  have hc : ∀ r ∈ socleFactoredDivisors m, r ≡ 1 [MOD 25] → r = 1 := by decide +kernel
  have ht : ∀ i ∈ socleFactoredDivisors m, 1 < i → 275 * i ≤ 7200 → (i ≤ 32 → 7200 ∣ i.factorial) →
      (∃ b ∈ socleFactoredDivisors (m / i), 1 < b ∧ b ≡ 1 [MOD 5]) → i ∈ [12,16,18,24].toFinset := by
    decide +kernel
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P₀ : Sylow 5 G := default
  have hP (P : Sylow 5 G) : Nat.card P = 25 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (hG.trans hn) hm
  by_contra! hno
  have hti := card_sylow_modEq_one_of_trivial_intersections P₀ (by
    intro P Q x hx hPx hQx
    by_contra hne
    let L := P.toSubgroup ⊓ Q.toSubgroup
    let H := normalizer (L : Set G)
    have hle (T : Sylow 5 G) (hle : L ≤ T) : T.toSubgroup ≤ H := by
      let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP T).1
      exact (le_centralizer_iff.mp (hle.trans (Subgroup.le_centralizer (H := T.toSubgroup)))).trans
        (centralizer_le_normalizer _)
    have hPH := hle P inf_le_left
    have hQH := hle Q inf_le_right
    have hH : H ≠ ⊤ := by
      intro he
      let : L.Normal := normalizer_eq_top_iff.mp he
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with hb | htop
      · have hxL : x ∈ L := ⟨hPx, hQx⟩
        exact hx (Subgroup.mem_bot.mp (hb ▸ hxL))
      · have hsmall : Nat.card L ≤ Nat.card P := card_le_of_le inf_le_left
        rw [htop, card_top, hG, hn, (hP P).1] at hsmall
        omega
    have hlarge : 275 ≤ Nat.card H := by
      by_contra! h
      exact hne (sylow_five_eq_in_small_subgroup h (hP P).1 hPH hQH)
    let U := P.subtype hPH
    let V := Q.subtype hQH
    let : Nontrivial (Sylow 5 H) := ⟨⟨U, V, fun h => hne (Sylow.subtype_injective h)⟩⟩
    have hU : Nat.card U = 25 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
    have hu := U.card_mul_index
    rw [hU] at hu
    have hmul := H.card_mul_index
    rw [← hu, hG, hn, Nat.mul_assoc] at hmul
    have hp := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 25) hmul
    have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
      (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
    have hfac := card_core_quotient_dvd_factorial H
    rw [← Subgroup.index_eq_card, hcore, Subgroup.index_bot, hG] at hfac
    have hd := ht H.index (socleFactoredDivisors_eq m ▸ Nat.mem_divisors.mpr ⟨hp ▸ dvd_mul_left _ _, by omega⟩)
      (one_lt_index_of_ne_top hH) ((Nat.mul_le_mul_right H.index hlarge).trans_eq (H.card_mul_index.trans hG))
      (fun _ => hfac) (by
        refine ⟨Nat.card (Sylow 5 H), ?_, Finite.one_lt_card, card_sylow_modEq_one 5 H⟩
        rw [socleFactoredDivisors_eq, ← hp, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
        exact Nat.mem_divisors.mpr ⟨U.card_dvd_index, U.toSubgroup.index_ne_zero_of_finite⟩)
    have hd' : H.index ∈ [12,16].toFinset := by
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hd ⊢
      rcases hd with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      all_goals
        exfalso
        have h1 : Nat.card L ≠ 1 := by
          intro he
          exact hx (Subgroup.mem_bot.mp ((Subgroup.card_eq_one.mp he) ▸ (show x ∈ L from ⟨hPx,hQx⟩)))
        have h25 : Nat.card L ≠ 25 := by
          intro he
          have hLP := eq_of_le_of_card_ge (show L ≤ P.toSubgroup from inf_le_left) ((hP P).1.trans he.symm).le
          have hLQ := eq_of_le_of_card_ge (show L ≤ Q.toSubgroup from inf_le_right) ((hP Q).1.trans he.symm).le
          exact hne (Sylow.ext (hLP.symm.trans hLQ))
        have hdiv : Nat.card L ∣ 25 := (hP P).1 ▸ card_dvd_of_le (show L ≤ P.toSubgroup from inf_le_left)
        have htest : ∀ a ∈ (25 : ℕ).divisors, a ≠ 1 → a ≠ 25 → a = 5 := by decide +kernel
        have hL := htest _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) h1 h25
        have hdegree := Order7200.card_lines_mul_normalizer L
        have he : Nat.card (Order7200.Lines L) = H.index :=
          Nat.eq_of_mul_eq_mul_right Nat.card_pos (hdegree.trans ((Nat.mul_comm _ _).trans H.card_mul_index).symm)
        apply Order7200.line_count_obstruction hG hL P inf_le_left (he.trans h) rfl
        have hcount := U.card_dvd_index
        have hcong := card_sylow_modEq_one 5 H
        have hgt : 1 < Nat.card (Sylow 5 H) := Finite.one_lt_card
        rw [h] at hp
        change U.index * _ = 288 at hp
      · left
        refine ⟨rfl, ?_⟩
        have h16 : U.index = 16 := by omega
        rw [h16] at hcount
        exact (by decide +kernel : ∀ a ∈ (16 : ℕ).divisors, 1 < a → a ≡ 1 [MOD 5] → a = 16) _
          (Nat.mem_divisors.mpr ⟨hcount, by decide⟩) hgt hcong
      · right
        refine ⟨rfl, ?_⟩
        have h12 : U.index = 12 := by omega
        rw [h12] at hcount
        exact (by decide +kernel : ∀ a ∈ (12 : ℕ).divisors, 1 < a → a ≡ 1 [MOD 5] → a = 6) _
          (Nat.mem_divisors.mpr ⟨hcount, by decide⟩) hgt hcong
    obtain ⟨f, hf⟩ := exists_embedding_of_simple_subgroup_index H hH rfl
    exact hno H.index hd' f hf)
  rw [(hP P₀).1] at hti
  have he := hc _ (socleFactoredDivisors_eq m ▸ Nat.mem_divisors.mpr ⟨(hP P₀).2 ▸ P₀.card_dvd_index, by omega⟩) hti
  let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp he.le
  let : P₀.toSubgroup.Normal := P₀.normal_of_subsingleton
  have hcard := (hP P₀).1
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P₀.toSubgroup with hb | htop
  · rw [hb, card_bot] at hcard
    contradiction
  · rw [htop, card_top, hG, hn] at hcard
    omega

end Erdos1160.SeedThirteen

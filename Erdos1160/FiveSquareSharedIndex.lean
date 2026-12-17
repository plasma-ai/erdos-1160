module

public import Erdos1160.SharedSylowPermutationDegree
import all Erdos1160.SmallProperSylowFiveSquare

@[expose] public section

open Finset Subgroup Equiv

namespace Erdos1160.SeedThirteen

/-- A shared five-subgroup forces an index in the supplied list. Its normalizer has order at least 275. -/
theorem exists_five_square_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {m n : ℕ} (hG : Nat.card G = n) (hn : n = 25 * m) (hm : ¬ 5 ∣ m) (hm1 : 1 < m)
    (D : Finset ℕ) (hc : ∀ r ∈ socleFactoredDivisors m, r ≡ 1 [MOD 25] → r = 1)
    (ht : ∀ i ∈ socleFactoredDivisors m, 1 < i → 275 * i ≤ n → (i ≤ 32 → n ∣ i.factorial) →
      (∃ b ∈ socleFactoredDivisors (m / i), 1 < b ∧ b ≡ 1 [MOD 5]) → i ∈ D) :
    ∃ d ∈ D, ∃ f : G →* Perm (Fin d), Function.Injective f := by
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
    obtain ⟨f, hf⟩ := exists_embedding_of_simple_subgroup_index H hH rfl
    exact hno H.index hd f hf)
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem action_degrees_of_simple_order4200 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 4200) :
    ∃ d ∈ [14].toFinset, ∃ f : G →* Perm (Fin d), Function.Injective f :=
  exists_five_square_index (m := 168) hG (by decide) (by decide) (by decide) _
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem action_degrees_of_simple_order4800 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 4800) :
    ∃ d ∈ [12, 16].toFinset, ∃ f : G →* Perm (Fin d), Function.Injective f :=
  exists_five_square_index (m := 192) hG (by decide) (by decide) (by decide) _
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem action_degrees_of_simple_order5400 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 5400) :
    ∃ d ∈ [12, 18].toFinset, ∃ f : G →* Perm (Fin d), Function.Injective f :=
  exists_five_square_index (m := 216) hG (by decide) (by decide) (by decide) _
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem action_degrees_of_simple_order6600 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6600) :
    ∃ d ∈ [11, 12, 22, 24].toFinset, ∃ f : G →* Perm (Fin d), Function.Injective f :=
  exists_five_square_index (m := 264) hG (by decide) (by decide) (by decide) _
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem action_degrees_of_simple_order7200 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 7200) :
    ∃ d ∈ [12, 16, 18, 24].toFinset, ∃ f : G →* Perm (Fin d), Function.Injective f :=
  exists_five_square_index (m := 288) hG (by decide) (by decide) (by decide) _
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem action_degrees_of_simple_order8100 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 8100) :
    ∃ d ∈ [18, 27].toFinset, ∃ f : G →* Perm (Fin d), Function.Injective f :=
  exists_five_square_index (m := 324) hG (by decide) (by decide) (by decide) _
    (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedThirteen

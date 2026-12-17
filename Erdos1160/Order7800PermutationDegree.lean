module

public import Erdos1160.FiveSquareSharedIndex
public import Erdos1160.IndexPrimeTwoGeneratorCount
import all Erdos1160.SmallProperSylowFiveSquare

@[expose] public section

open Finset Subgroup Equiv

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exists_faithful_action_of_simple_order7800 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 7800) : ∃ f : G →* Perm (Fin 26), Function.Injective f := by
  let m : ℕ := 312
  have hn : 7800 = 25 * m := rfl
  have hm : ¬ 5 ∣ m := by decide
  have hm1 : 1 < m := by decide
  have hc : ∀ r ∈ socleFactoredDivisors m, r ≡ 1 [MOD 25] → r = 1 ∨ r = 26 := by decide +kernel
  have ht : ∀ i ∈ socleFactoredDivisors m, 1 < i → 275 * i ≤ 7800 → (i ≤ 32 → 7800 ∣ i.factorial) →
      (∃ b ∈ socleFactoredDivisors (m / i), 1 < b ∧ b ≡ 1 [MOD 5]) → i ≤ 26 := by decide +kernel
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
    obtain ⟨e,hi⟩ := exists_embedding_perm_of_le hd ⟨f,hf⟩
    exact hno e hi)
  rw [(hP P₀).1] at hti
  have he := hc _ (socleFactoredDivisors_eq m ▸ Nat.mem_divisors.mpr ⟨(hP P₀).2 ▸ P₀.card_dvd_index, by omega⟩) hti
  rcases he with he | he
  swap
  · let H := normalizer (P₀ : Set G)
    have hi : H.index = 26 := (Sylow.card_eq_index_normalizer P₀).symm.trans he
    have hp : H ≠ ⊤ := fun hh => by simp [hh] at hi
    obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index H hp hi
    exact hno f hf
  let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp he.le
  let : P₀.toSubgroup.Normal := P₀.normal_of_subsingleton
  have hcard := (hP P₀).1
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P₀.toSubgroup with hb | htop
  · rw [hb, card_bot] at hcard
    contradiction
  · rw [htop, card_top, hG, hn] at hcard
    omega

theorem order7800_sylow_sup {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 7800) (P : Sylow 5 G) (T : Sylow 13 G) : P.toSubgroup ⊔ T.toSubgroup = ⊤ := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let J := P.toSubgroup ⊔ T.toSubgroup
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 312) hG (by decide)
  have hT := sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 600) hG (by decide)
  have hidx : J.index ∣ 24 := Nat.dvd_gcd
    (hP.2 ▸ index_dvd_of_le (show P.toSubgroup ≤ J from le_sup_left))
    (hT.2 ▸ index_dvd_of_le (show T.toSubgroup ≤ J from le_sup_right))
  by_contra hJ
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal J.normalCore).resolve_right
    (fun he => hJ (top_le_iff.mp (he ▸ J.normalCore_le)))
  have hf := J.index_normalCore_dvd_factorial_index
  rw [hcore, index_bot, hG] at hf
  have hi := (by decide +kernel : ∀ i ∈ (24 : ℕ).divisors, 7800 ∣ i.factorial → i = 24) _
    (Nat.mem_divisors.mpr ⟨hidx, by decide⟩) hf
  have hJc := J.card_mul_index
  rw [hi,hG] at hJc
  have hc : Nat.card J = 325 := by omega
  let U := T.subtype (show T.toSubgroup ≤ J from le_sup_right)
  have hU := sylow_card_index_of_card_eq_prime_pow_mul U (a := 1) (k := 25) hc (by decide)
  have hlocal := (by decide +kernel : ∀ a ∈ (25 : ℕ).divisors, a ≡ 1 [MOD 13] → a = 1) _
    (Nat.mem_divisors.mpr ⟨hU.2 ▸ U.card_dvd_index, by decide⟩) (card_sylow_modEq_one 13 J)
  let : Subsingleton (Sylow 13 J) := Finite.card_le_one_iff_subsingleton.mp hlocal.le
  have hn : J ≤ normalizer (T : Set G) :=
    (normal_subgroupOf_iff_le_normalizer (show T.toSubgroup ≤ J from le_sup_right)).mp U.normal_of_subsingleton
  have hng : Nat.card (Sylow 13 G) ∣ 24 := by
    rw [T.card_eq_index_normalizer, ← hi]
    exact index_dvd_of_le hn
  have hone := (by decide +kernel : ∀ a ∈ (24 : ℕ).divisors, a ≡ 1 [MOD 13] → a = 1) _
    (Nat.mem_divisors.mpr ⟨hng, by decide⟩) (card_sylow_modEq_one 13 G)
  let : Subsingleton (Sylow 13 G) := Finite.card_le_one_iff_subsingleton.mp hone.le
  let : T.toSubgroup.Normal := T.normal_of_subsingleton
  have ht := hT.1
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal T.toSubgroup with hh | hh
  · rw [hh,card_bot] at ht
    contradiction
  · rw [hh,card_top,hG] at ht
    contradiction

end Erdos1160.SeedThirteen

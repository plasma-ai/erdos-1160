module

public import Erdos1160.FiveSquareSharedIndex
public import Erdos1160.TISylowCount
public import Erdos1160.PrimeSingularElements
public import Erdos1160.PrimeSylowElements
public import Erdos1160.IndexPrimeTwoGeneratorCount
import all Erdos1160.SmallProperSylowFiveSquare

@[expose] public section

open Finset Subgroup Equiv

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exists_faithful_action_of_simple_order13800 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 13800) : ∃ f : G →* Perm (Fin 46), Function.Injective f := by
  let m : ℕ := 552
  have hn : 13800 = 25 * m := rfl
  have hm : ¬ 5 ∣ m := by decide
  have hm1 : 1 < m := by decide
  have hc : ∀ r ∈ socleFactoredDivisors m, r ≡ 1 [MOD 25] → r = 1 ∨ r = 276 := by decide +kernel
  have ht : ∀ i ∈ socleFactoredDivisors m, 1 < i → 275 * i ≤ 13800 → (i ≤ 32 → 13800 ∣ i.factorial) →
      (∃ b ∈ socleFactoredDivisors (m / i), 1 < b ∧ b ≡ 1 [MOD 5]) → i ≤ 46 := by decide +kernel
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P₀ : Sylow 5 G := default
  have hP (P : Sylow 5 G) : Nat.card P = 25 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (hG.trans hn) hm
  by_contra! hno
  have hTI : ∀ {P Q : Sylow 5 G} {x : G}, x ≠ 1 → x ∈ P.toSubgroup → x ∈ Q.toSubgroup → P = Q := by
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
    exact hno e hi
  have hti := card_sylow_modEq_one_of_trivial_intersections P₀ (fun hx hu hv => hTI hx hu hv)
  rw [(hP P₀).1] at hti
  have he := hc _ (socleFactoredDivisors_eq m ▸ Nat.mem_divisors.mpr ⟨(hP P₀).2 ▸ P₀.card_dvd_index, by omega⟩) hti
  rcases he with he | he
  swap
  · let : Fact (Nat.Prime 23) := ⟨by decide⟩
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let V : Sylow 23 G := default
    have hV (P : Sylow 23 G) : Nat.card P = 23 ∧ P.index = 600 :=
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 600) hG (by decide)
    have hcount : Nat.card (Sylow 23 G) = 300 := by
      have ht : ∀ r ∈ socleFactoredDivisors 600, r ≡ 1 [MOD 23] → r ≤ 46 ∨ r = 300 := by decide +kernel
      rcases ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨(hV V).2 ▸ V.card_dvd_index,by decide⟩)
        (card_sylow_modEq_one 23 G) with h | h
      · have hproper : V.toSubgroup ≠ ⊤ := by
          intro hh
          have hv := (hV V).1
          rw [hh,card_top,hG] at hv
          contradiction
        have hn : normalizer (V : Set G) ≠ ⊤ := by
          intro hh
          let : V.toSubgroup.Normal := normalizer_eq_top_iff.mp hh
          have hb := (IsSimpleGroup.eq_bot_or_eq_top_of_normal V.toSubgroup).resolve_right hproper
          have hv := (hV V).1
          rw [hb,card_bot] at hv
          contradiction
        exact (by
          obtain ⟨f,hf⟩ := exists_embedding_perm_of_le h (exists_embedding_of_simple_subgroup_index _ hn V.card_eq_index_normalizer.symm)
          exact (hno f hf).elim)
      · exact h
    have h3 := card_le_prime_mul_card_prime_singular (G := G) (p := 3) (fun Q =>
      (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 4600) hG (by decide)).1)
    have h23 := sylow_card_mul_pred_le_card_orderOf (fun Q => (hV Q).1)
    have h5 := card_nonidentity_prime_power_order_eq_sylow_mul_pred (p := 5) (k := 2) (fun Q => (hP Q).1) hTI
    rw [he] at h5
    rw [hcount] at h23
    let B : Set G := {x | orderOf x = 23}
    let C : Set G := {x | 3 ∣ orderOf x}
    let D : Set G := {x | x ≠ 1 ∧ orderOf x ∣ 25}
    have hBC : Disjoint B C := Set.disjoint_left.mpr fun x (h : orderOf x = 23) (h' : 3 ∣ orderOf x) =>
      (by decide : ¬ 3 ∣ 23) (h ▸ h')
    have hBD : Disjoint B D := Set.disjoint_left.mpr fun x (h : orderOf x = 23) (h' : x ≠ 1 ∧ orderOf x ∣ 25) =>
      (by decide : ¬ 23 ∣ 25) (h ▸ h'.2)
    have hCD : Disjoint C D := Set.disjoint_left.mpr fun x (h : 3 ∣ orderOf x) (h' : x ≠ 1 ∧ orderOf x ∣ 25) =>
      (by decide : ¬ 3 ∣ 25) (h.trans h'.2)
    have hlim := Set.ncard_le_ncard (Set.subset_univ ((B ∪ C) ∪ D))
    rw [Set.ncard_union_eq (show Disjoint (B ∪ C) D from disjoint_sup_left.mpr ⟨hBD,hCD⟩),Set.ncard_union_eq hBC,Set.ncard_univ,hG] at hlim
    change 300 * (23 - 1) ≤ B.ncard at h23
    change D.ncard = 276 * (25 - 1) at h5
    change Nat.card G ≤ 3 * C.ncard at h3
    rw [hG] at h3
    omega
  let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp he.le
  let : P₀.toSubgroup.Normal := P₀.normal_of_subsingleton
  have hcard := (hP P₀).1
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P₀.toSubgroup with hb | htop
  · rw [hb, card_bot] at hcard
    contradiction
  · rw [htop, card_top, hG, hn] at hcard
    omega

end Erdos1160.SeedThirteen

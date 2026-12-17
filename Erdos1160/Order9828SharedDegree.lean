module

public import Erdos1160.Order9828OddNormalizers
public import Erdos1160.Order9828Overgroups
public import Erdos1160.ScreenedSharedSylowDegree
public import Erdos1160.CrossSylowAction
import all Erdos1160.ScreenedSharedSylowDegree
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

theorem exists_faithful_action_of_simple_order9828 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 9828) (hns : ¬ Group.IsSolvable G) :
    ∃ f : G →* Perm (Fin 28), Function.Injective f := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfit (H : Subgroup G) (hH : H ≠ ⊤) (hi : H.index ≤ 28) :
      ∃ f : G →* Perm (Fin 28), Function.Injective f := by
    obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index H hH rfl
    let j := Perm.viaEmbeddingHom (Fin.castLEEmb hi)
    exact ⟨j.comp f,(Perm.viaEmbeddingHom_injective _).comp hf⟩

  have hP (P : Sylow 3 G) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 364) hG (by decide)
  let P : Sylow 3 G := default
  obtain ⟨hd,hpos,hmod,hfac⟩ := cross_sylow_count P (hG ▸ (by decide : 3 ∣ 9828)) hns (hP P).2
  rw [hG] at hfac
  have hnorm (K : Subgroup G) (hc : Nat.card K = 27 ∨ Nat.card K = 9) :
      ¬4 ∣ Nat.card (normalizer (K : Set G)) := by
    apply order9828_four_not_dvd_normalizer G hG hns
    · rcases hc with h | h <;> rw [h] <;> decide
    · rcases hc with h | h <;> rw [h] <;> decide
  let N := normalizer (P : Set G)
  have hi : N.index = Nat.card (Sylow 3 G) := P.card_eq_index_normalizer.symm
  have hN : Nat.card N = 9828 / Nat.card (Sylow 3 G) := by
    have hm := N.card_mul_index.trans hG
    rw [hi] at hm
    rw [← hm,Nat.mul_div_cancel _ Nat.card_pos]
  have hnot4 := hnorm P.toSubgroup (Or.inl (hP P).1)
  change ¬4 ∣ Nat.card N at hnot4
  have hnot189 := order9828_card_ne_189 G hG hns N
  rw [hN] at hnot4 hnot189
  have hnum : ∀ r ∈ (364 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 3] → (r ≤ 32 → 9828 ∣ r.factorial) →
      (¬4 ∣ 9828 / r) → 9828 / r ≠ 189 → r ≤ 28 ∨ ¬3 ^ 2 ∣ r - 1 := by decide +kernel
  rcases hnum _ hd hpos hmod (fun _ => hfac) hnot4 hnot189 with h | h
  · exact hfit N (fun he => by rw [he,index_top] at hi; omega) (hi ▸ h)
  · obtain ⟨Q,T,hne,hL⟩ := exists_shared_sylow_subgroup_of_count (v := 9) (fun P => (hP P).1)
      (by decide : 0 < 3 ^ 3) h (by decide +kernel)
    let L := Q.toSubgroup ⊓ T.toSubgroup
    let H := normalizer (L : Set G)
    have hle (S : Sylow 3 G) (hLS : L ≤ S) : S.toSubgroup ≤ H := by
      let U := L.subgroupOf S.toSubgroup
      have hU : Nat.card U = 9 := (Nat.card_congr (subgroupOfEquivOfLe hLS).toEquiv).trans hL
      have hidx : U.index = (Nat.card S).minFac := by
        rw [Subgroup.index_eq_card_div,hU,(hP S).1]
        decide +kernel
      exact (normal_subgroupOf_iff_le_normalizer hLS).mp (normal_of_index_eq_minFac_card hidx)
    have hQH := hle Q inf_le_left
    have hTH := hle T inf_le_right
    have hH : H ≠ ⊤ := by
      intro he
      let : L.Normal := normalizer_eq_top_iff.mp he
      change Nat.card L = 9 at hL
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with h | h <;> rw [h] at hL
      · rw [card_bot] at hL
        omega
      · rw [card_top,hG] at hL
        omega
    let A := Q.subtype hQH
    let B := T.subtype hTH
    let : Nontrivial (Sylow 3 H) := ⟨⟨A,B,fun he => hne (Sylow.subtype_injective he)⟩⟩
    have hcnt : 1 < Nat.card (Sylow 3 H) := Finite.one_lt_card
    have hm : Nat.card (Sylow 3 H) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 H
    have hcnt4 : 4 ≤ Nat.card (Sylow 3 H) := by change _ % 3 = _ at hm; omega
    have hidx := Nat.le_of_dvd (Nat.pos_of_ne_zero A.toSubgroup.index_ne_zero_of_finite) A.card_dvd_index
    have hA : Nat.card A = 27 := (Nat.card_congr (subgroupOfEquivOfLe hQH).toEquiv).trans (hP Q).1
    have hmul := A.card_mul_index
    rw [hA] at hmul
    have h4 := hnorm L (Or.inr hL)
    change ¬4 ∣ Nat.card H at h4
    have hmH := H.card_mul_index.trans hG
    have hcardH : Nat.card H = 9828 / H.index := by
      rw [← hmH,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
    have h189 := order9828_card_ne_189 G hG hns H
    rw [hcardH] at h4 h189
    have hbound : 108 * H.index ≤ 9828 := (Nat.mul_le_mul_right H.index (by omega : 108 ≤ Nat.card H)).trans_eq hmH
    have hiH : H.index ∣ 364 := (hP Q).2 ▸ index_dvd_of_le hQH
    have htab : ∀ d ∈ (364 : ℕ).divisors, 108*d ≤ 9828 → (¬4 ∣ 9828 / d) → 9828 / d ≠ 189 → d ≤ 28 := by decide +kernel
    exact hfit H hH (htab _ (Nat.mem_divisors.mpr ⟨hiH,by decide⟩) hbound h4 h189)

end Erdos1160.SeedFourteen

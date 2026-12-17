module

public import Erdos1160.FiveSquareSharedIndex
public import Erdos1160.IndexPrimeTwoGeneratorCount
import all Erdos1160.SmallProperSylowFiveSquare

@[expose] public section

open Finset Subgroup Equiv

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem subgroup_index_of_simple_order15600 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 15600) : ∃ H : Subgroup G, H ≠ ⊤ ∧ (H.index ≤ 39 ∨ H.index = 52) := by
  let m : ℕ := 624
  have hn : 15600 = 25 * m := rfl
  have hm : ¬ 5 ∣ m := by decide
  have hm1 : 1 < m := by decide
  have hc : ∀ r ∈ socleFactoredDivisors m, r ≡ 1 [MOD 25] → r = 1 ∨ r = 26 := by decide +kernel
  have ht : ∀ i ∈ socleFactoredDivisors m, 1 < i → 275 * i ≤ 15600 → (i ≤ 32 → 15600 ∣ i.factorial) →
      (∃ b ∈ socleFactoredDivisors (m / i), 1 < b ∧ b ≡ 1 [MOD 5]) → i ≤ 39 ∨ i = 52 := by decide +kernel
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P₀ : Sylow 5 G := default
  have hP (P : Sylow 5 G) : Nat.card P = 25 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (hG.trans hn) hm
  by_contra hfail
  have hno (H : Subgroup G) (hh : H ≠ ⊤) (hd : H.index ≤ 39 ∨ H.index = 52) : False := hfail ⟨H, hh, hd⟩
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
    exact hno H hH hd)
  rw [(hP P₀).1] at hti
  have he := hc _ (socleFactoredDivisors_eq m ▸ Nat.mem_divisors.mpr ⟨(hP P₀).2 ▸ P₀.card_dvd_index, by omega⟩) hti
  rcases he with he | he
  swap
  · let H := normalizer (P₀ : Set G)
    have hi : H.index = 26 := (Sylow.card_eq_index_normalizer P₀).symm.trans he
    have hp : H ≠ ⊤ := fun hh => by simp [hh] at hi
    exact hno H hp (Or.inl (by omega))
  let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp he.le
  let : P₀.toSubgroup.Normal := P₀.normal_of_subsingleton
  have hcard := (hP P₀).1
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P₀.toSubgroup with hb | htop
  · rw [hb, card_bot] at hcard
    contradiction
  · rw [htop, card_top, hG, hn] at hcard
    omega


/-- The action on 52 cosets is transitive, and an element of order 13 fixes no coset. -/
theorem faithful_transitive_order15600 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 15600)
    {H : Subgroup G} (hH : H ≠ ⊤) (hi : H.index = 52) : ∃ f : G →* Perm (Fin 52), Function.Injective f ∧
    (∀ a b : Fin 52, ∃ g : G, f g a = b) ∧ (∀ z : G, orderOf z = 13 → ∀ a : Fin 52, f z a ≠ a) := by
  let X := G ⧸ H
  let u := MulAction.toPermHom G X
  let e := (Finite.equivFin X).trans (finCongr (H.index_eq_card.symm.trans hi))
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => hH (top_le_iff.mp (h ▸ H.normalCore_le)))
  have hu := (MonoidHom.ker_eq_bot_iff u).mp (H.normalCore_eq_ker.symm.trans hc)
  refine ⟨e.permCongrHom.toMonoidHom.comp u, e.permCongrHom.injective.comp hu, ?_, ?_⟩
  · intro a b
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (e.symm a) (e.symm b)
    exact ⟨g, (congrArg e hg).trans (e.apply_symm_apply b)⟩
  · intro z hz a ha
    have he : z • e.symm a = e.symm a := e.injective (ha.trans (e.apply_symm_apply a).symm)
    obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective (e.symm a)
    rw [← hv] at he
    have he' := he.symm
    change (QuotientGroup.mk v : X) = QuotientGroup.mk (z * v) at he'
    have hm : MulAut.conj v⁻¹ z ∈ H := by
      simpa only [MulAut.conj_apply, inv_inv, mul_assoc] using QuotientGroup.eq.mp he'
    have ho : orderOf (MulAut.conj v⁻¹ z) = 13 :=
      (orderOf_injective (MulAut.conj v⁻¹).toMonoidHom (MulAut.conj v⁻¹).injective _).trans hz
    have hcard := H.card_mul_index
    rw [hi, hG] at hcard
    have hd := H.orderOf_dvd_natCard hm
    rw [ho, show Nat.card H = 300 by omega] at hd
    exact (by decide : ¬ 13 ∣ 300) hd

end Erdos1160.SeedThirteen

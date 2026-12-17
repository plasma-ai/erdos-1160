module

public import Erdos1160.Order2520SevenOvergroups
import Mathlib.GroupTheory.Coset.Basic

/-!
# Generating the two smaller order-2520 branches
-/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order2520

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

omit [Finite G] in
/-- An involution has a conjugate outside every proper subgroup of a finite simple group. -/
private theorem exists_involution_outside (H : Subgroup G) (hH : H ≠ ⊤) (t : G) (ht : orderOf t = 2) :
    ∃ u : G, orderOf u = 2 ∧ u ∉ H := by
  have hb := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => hH (top_le_iff.mp (h ▸ H.normalCore_le)))
  by_contra! hn
  have hmem : t ∈ H.normalCore := fun g => hn ((MulAut.conj g) t) (((MulAut.conj g).orderOf_eq t).trans ht)
  have he : t = 1 := mem_bot.mp (hb ▸ hmem)
  rw [he,orderOf_one] at ht
  omega

omit [IsSimpleGroup G] in
theorem order2520_seven_normalizer_generated [Fact (Nat.Prime 7)] (P : Sylow 7 G)
    (hG : Nat.card G = 2520) (hs : Nat.card (Sylow 7 G) = 120) :
    ∃ z a : G, orderOf z = 7 ∧ zpowers z = P.toSubgroup ∧ a ∈ normalizer (P : Set G) ∧
      zpowers z ⊔ zpowers a = normalizer (P : Set G) := by
  let N := normalizer (P : Set G)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP : Nat.card P = 7 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 360) hG (by decide)).1
  have hN : Nat.card N = 21 := by
    have he := N.card_mul_index
    rw [← P.card_eq_index_normalizer,hs,hG] at he
    omega
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (by rw [hN]; decide)
  have hz' := (Subgroup.orderOf_coe z).trans hz
  have ha' := (Subgroup.orderOf_coe a).trans ha
  have hzp : zpowers (z : G) = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    (by rw [Nat.card_zpowers,hz',hP])
  let J := zpowers (z : G) ⊔ zpowers (a : G)
  have hJN : J ≤ N := sup_le (hzp.symm ▸ P.le_normalizer) (zpowers_le.mpr a.property)
  have hd3 : 3 ∣ Nat.card J := (Nat.card_zpowers (a : G)).trans ha' ▸
    card_dvd_of_le (show zpowers (a : G) ≤ J from le_sup_right)
  have hd7 : 7 ∣ Nat.card J := (Nat.card_zpowers (z : G)).trans hz' ▸
    card_dvd_of_le (show zpowers (z : G) ≤ J from le_sup_left)
  have hd : 21 ∣ Nat.card J := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd hd3 hd7
  exact ⟨z,a,hz',hzp,a.property,eq_of_le_of_card_ge hJN (hN ▸ Nat.le_of_dvd Nat.card_pos hd)⟩

/-- In the nonmaximal case two involutions extend the normalizer to the whole group. -/
theorem order2520_two_involutions [Fact (Nat.Prime 7)] (P : Sylow 7 G)
    (hG : Nat.card G = 2520) (hs : Nat.card (Sylow 7 G) = 120)
    (M : Subgroup G) (hlt : normalizer (P : Set G) < M) (hM : M ≠ ⊤) :
    ∃ t u : G, t^2 = 1 ∧ u^2 = 1 ∧ (normalizer (P : Set G) ⊔ zpowers t) ⊔ zpowers u = ⊤ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 21 := by
    have he := N.card_mul_index
    rw [← P.card_eq_index_normalizer,hs,hG] at he
    omega
  have h168 := (order2520_strict_seven_overgroup hG P hs M hlt hM).1
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := M) 2 (by rw [h168]; decide)
  have hv' := (Subgroup.orderOf_coe v).trans hv
  have hvN : (v : G) ∉ N := fun h => (by decide : ¬2 ∣ 21) (hN ▸ hv' ▸ N.orderOf_dvd_natCard h)
  have hNM : N ⊔ zpowers (v : G) = M := by
    have hle : N ⊔ zpowers (v : G) ≤ M := sup_le hlt.le (zpowers_le.mpr v.property)
    have hslt : N < N ⊔ zpowers (v : G) := lt_of_le_of_ne le_sup_left fun h => hvN (by
      rw [h]
      exact (show zpowers (v : G) ≤ N ⊔ zpowers (v : G) from le_sup_right) (mem_zpowers _))
    have ha := (order2520_strict_seven_overgroup hG P hs _ hslt (fun h => hM (top_le_iff.mp (h ▸ hle)))).1
    exact eq_of_le_of_card_ge hle (h168.trans ha.symm).le
  obtain ⟨u,hu,huM⟩ := exists_involution_outside M hM (v : G) hv'
  have ht : M ⊔ zpowers u = ⊤ := by
    by_contra h
    have hm : M < M ⊔ zpowers u := lt_of_le_of_ne le_sup_left fun h => huM (by
      rw [h]
      exact (show zpowers u ≤ M ⊔ zpowers u from le_sup_right) (mem_zpowers _))
    have hc := (order2520_strict_seven_overgroup hG P hs _ (hlt.trans hm) h).1
    have hn := card_lt_of_lt hm
    omega
  exact ⟨v,u,hv' ▸ pow_orderOf_eq_one _,hu ▸ pow_orderOf_eq_one _,by rw [hNM,ht]⟩

omit [IsSimpleGroup G] in
/-- A Sylow subgroup fixes only the base coset of any subgroup containing its normalizer.
This uses conjugacy of Sylow subgroups inside the coset stabilizer. -/
theorem coset_fixed_by_normalized_sylow {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (M : Subgroup G) (hNM : normalizer (P : Set G) ≤ M) (z : G) (hz : zpowers z = P.toSubgroup) :
    ∀ x : G ⧸ M, z • x = x ↔ x = ((1 : G) : G ⧸ M) := by
  intro x
  have hPM := P.le_normalizer.trans hNM
  constructor
  · intro hf
    have hps : P.toSubgroup ≤ stabilizer G x := hz ▸ zpowers_le.mpr hf
    induction x using Quotient.inductionOn' with
    | _ g =>
      let R := g⁻¹ • P
      have hRM : R.toSubgroup ≤ M := by
        rintro _ ⟨v,hv,rfl⟩
        have h := (QuotientGroup.eq.mp ((hps hv).symm) : g⁻¹ * (v*g) ∈ M)
        simpa [MulAut.conj_apply,mul_assoc] using h
      obtain ⟨w,hw⟩ := exists_smul_eq M (R.subtype hRM) (P.subtype hPM)
      rw [Sylow.smul_subtype] at hw
      have he := Sylow.subtype_injective hw
      have hn : (w : G) * g⁻¹ ∈ normalizer (P : Set G) := Sylow.smul_eq_iff_mem_normalizer.mp
        (by rw [mul_smul]; exact he)
      have hg : g⁻¹ ∈ M := (M.mul_mem_cancel_left w.property).mp (hNM hn)
      exact QuotientGroup.eq.mpr (by simpa using hg)
  · rintro rfl
    apply QuotientGroup.eq.mpr
    simpa using M.inv_mem (hPM (hz ▸ mem_zpowers z))

end Erdos1160.Order2520

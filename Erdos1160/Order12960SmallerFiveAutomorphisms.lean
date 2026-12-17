module

public import Erdos1160.OrderThirty
public import Erdos1160.PrimeCofactor
public import Erdos1160.PrimeSuccessorGeneratorGrowth
public import Erdos1160.SeedThirteenPrimeSocleDivisors
import all Erdos1160.PrimeSuccessorGeneratorGrowth
import all Erdos1160.SimplePrimeGenerationRank

/-! # Automorphisms at order 12960 with a small set of Sylow five-subgroups -/

@[expose] public section

open Finset Subgroup Erdos1160.SeedThirteen

namespace Erdos1160.SeedFifteen

private theorem five_generated_of_normal_five {G : Type*} [Group G] [Finite G]
    (T : Finset G) (ho : ∀ x ∈ T, orderOf x = 5) (N : Subgroup (closure (T : Set G))) [N.Normal]
    (h5 : Nat.card N = 5) (hcop : (Nat.card (closure (T : Set G)) / 5).Coprime 5) :
    Nat.card (closure (T : Set G)) ≤ 5 := by
  let H := closure (T : Set G)
  have he := N.card_eq_card_quotient_mul_card_subgroup
  change Nat.card H = Nat.card (H ⧸ N) * Nat.card N at he
  rw [h5] at he
  have hq : Nat.card (H ⧸ N) = Nat.card H / 5 := by omega
  have hle : H ≤ N.map H.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    let y : H := ⟨x, subset_closure hx⟩
    have hy : orderOf y = 5 := (orderOf_coe y).symm.trans (ho x hx)
    have hy5 := (orderOf_map_dvd (QuotientGroup.mk' N) y).trans (dvd_of_eq hy)
    have hyq := (orderOf_dvd_natCard ((QuotientGroup.mk' N) y)).trans (dvd_of_eq hq)
    have h1 := Nat.dvd_gcd hyq hy5
    rw [show (Nat.card H / 5).gcd 5 = 1 from hcop] at h1
    exact ⟨y, (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)), rfl⟩
  exact (card_le_of_le hle).trans_eq ((card_map_of_injective H.subtype_injective).trans h5)

private theorem not_thirty_or_forty_of_five_generators {G : Type*} [Group G] [Finite G]
    (T : Finset G) (ho : ∀ x ∈ T, orderOf x = 5)
    (hs : Nat.card (closure (T : Set G)) = 30 ∨ Nat.card (closure (T : Set G)) = 40) : False := by
  rcases hs with he | he
  · obtain ⟨N, hn, hc⟩ := exists_normal_five_of_card_thirty (G := closure (T : Set G)) he
    let : N.Normal := hn
    have h := five_generated_of_normal_five T ho N hc (by rw [he]; decide)
    omega
  · have ht : ∀ d ∈ (8 : ℕ).divisors, d ≡ 1 [MOD 5] → d = 1 := by decide +kernel
    obtain ⟨N, hn, hc⟩ := exists_normal_prime_of_unique_sylow_count (G := closure (T : Set G))
      (m := 8) Nat.prime_five (by decide)
      (fun d hd => ht d (Nat.mem_divisors.mpr ⟨hd, by decide⟩)) he
    let : N.Normal := hn
    have h := five_generated_of_normal_five T ho N hc (by rw [he]; decide)
    omega

set_option maxRecDepth 8192 in
private theorem order12960_final_growth_test :
    ∀ d ∈ socleFactoredDivisors 12960, 5 ∣ d → d < 12960 →
    (12960 / d ≤ 32 → 12960 ∣ (12960 / d).factorial) → d < 41 * 6 * 6 := by decide +kernel

theorem four_five_generators_of_order12960 {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 12960) :
    ∃ T : Finset G, T.card ≤ 4 ∧ (∀ z ∈ T, orderOf z = 5) ∧ closure (T : Set G) = ⊤ := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (hg ▸ (by decide : 5 ∣ 12960))
  have grow (T : Finset G) (hxT : x ∈ T) (hgen : closure (T : Set G) ≠ ⊤) :
      ∃ z, orderOf z = 5 ∧
        Nat.card (closure (T : Set G)) * 6 ≤
          Nat.card (closure ((insert z T : Finset G) : Set G)) := by
    let H := closure (T : Set G)
    obtain ⟨z, hz, hout⟩ := prime_order_outside Nat.prime_five x hx H hgen
    let K := closure ((insert z T : Finset G) : Set G)
    have hHK : H ≤ K := closure_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    have hpH : 5 ∣ Nat.card H := hx ▸ H.orderOf_dvd_natCard (subset_closure hxT)
    exact ⟨z, hz, successor_growth Nat.card_pos (card_dvd_of_le hHK) hpH
      (card_mul_prime_le_of_adjoin Nat.prime_five hHK hz hout
        (subset_closure (mem_insert_self _ _)))
      (fun h => (by decide : ¬ 25 ∣ 12960) (h.trans (hg ▸ K.card_subgroup_dvd_card)))⟩
  let T₁ : Finset G := {x}
  have h1 : Nat.card (closure (T₁ : Set G)) = 5 := by
    change Nat.card (closure (({x} : Finset G) : Set G)) = 5
    rw [coe_singleton, ← zpowers_eq_closure, Nat.card_zpowers, hx]
  by_cases htop1 : closure (T₁ : Set G) = ⊤
  · exact ⟨T₁, by simp [T₁], by simpa [T₁] using hx, htop1⟩
  obtain ⟨y, hy, h2⟩ := grow T₁ (by simp [T₁]) htop1
  let T₂ := insert y T₁
  have o2 : ∀ z ∈ T₂, orderOf z = 5 := by simpa [T₂, T₁] using And.intro hy hx
  have h41 : 41 ≤ Nat.card (closure (T₂ : Set G)) := by
    have hdd : Nat.card (closure (T₂ : Set G)) ∣ 12960 :=
      hg ▸ (closure (T₂ : Set G)).card_subgroup_dvd_card
    have htest : ∀ d ∈ socleFactoredDivisors 12960,
        30 ≤ d → d ≤ 40 → 5 ∣ d → d = 30 ∨ d = 40 := by decide +kernel
    have hx₂ : x ∈ closure (T₂ : Set G) := subset_closure (show x ∈ T₂ by simp [T₂, T₁])
    have hfive : 5 ∣ Nat.card (closure (T₂ : Set G)) :=
      hx ▸ (closure (T₂ : Set G)).orderOf_dvd_natCard hx₂
    rw [h1] at h2
    change 5 * 6 ≤ Nat.card (closure (T₂ : Set G)) at h2
    by_contra! hlt
    exact not_thirty_or_forty_of_five_generators T₂ o2
      (htest _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hdd, by decide⟩)
        h2 (by omega) hfive)
  have c2 : T₂.card ≤ 2 := (card_insert_le _ _).trans (by simp [T₁])
  by_cases top2 : closure (T₂ : Set G) = ⊤
  · exact ⟨T₂, c2.trans (by decide), o2, top2⟩
  obtain ⟨z, hz, h3⟩ := grow T₂ (by simp [T₂, T₁]) top2
  let T₃ := insert z T₂
  have o3 : ∀ a ∈ T₃, orderOf a = 5 := by simpa [T₃] using And.intro hz o2
  have c3 : T₃.card ≤ 3 := (card_insert_le _ _).trans (by omega)
  by_cases top3 : closure (T₃ : Set G) = ⊤
  · exact ⟨T₃, c3.trans (by decide), o3, top3⟩
  obtain ⟨w, hw, h4⟩ := grow T₃ (by simp [T₃, T₂, T₁]) top3
  let T₄ := insert w T₃
  let H := closure (T₄ : Set G)
  refine ⟨T₄, (card_insert_le _ _).trans (by omega), by simpa [T₄] using And.intro hw o3,?_⟩
  by_contra he
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun ht => he (top_le_iff.mp (ht ▸ H.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial H
  rw [← index_eq_card, hc, index_bot, hg, H.index_eq_card_div, hg] at hf
  have h5 : 5 ∣ Nat.card H :=
    hx ▸ H.orderOf_dvd_natCard (subset_closure (show x ∈ T₄ by simp [T₄, T₃, T₂, T₁]))
  have hlt : Nat.card H < 12960 :=
    (card_lt_of_lt (lt_top_iff_ne_top.mpr he)).trans_eq (card_top.trans hg)
  have hsmall := order12960_final_growth_test _
    (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hg ▸ H.card_subgroup_dvd_card, by decide⟩)
    h5 hlt (fun _ => hf)
  change Nat.card (closure (T₂ : Set G)) * 6 ≤ Nat.card (closure (T₃ : Set G)) at h3
  change Nat.card (closure (T₃ : Set G)) * 6 ≤ Nat.card H at h4
  omega

theorem aut_12960_le_of_small_five (G : FiniteGrp.{0}) [IsSimpleGroup G] [Fact (Nat.Prime 5)]
    (hg : Nat.card G = 12960) (h5 : Nat.card (Sylow 5 G) ≤ 216) :
    Nat.card (MulAut G) ≤ 557256278016 := by
  obtain ⟨T, hT, ho, he⟩ := four_five_generators_of_order12960 hg
  have hP (P : Sylow 5 G) : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2592) hg (by decide)).1
  have hc := (card_prime_order_elements_le_sylow_mul hP).trans (Nat.mul_le_mul_right _ h5)
  exact (card_mulAut_le_prime_order_generator_choices T hT ho he
    (exists_prime_orderOf_dvd_card' (G := G) 5 (hg ▸ (by decide : 5 ∣ 12960)))).trans
    (Nat.pow_le_pow_left hc _)

end Erdos1160.SeedFifteen

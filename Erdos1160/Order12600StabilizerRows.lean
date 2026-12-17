module

public import Erdos1160.Order12600ProductSubgroups
import Erdos1160.OrderTwelveCharacteristic

/-! # Orbit stabilizer labels for the degree-42 action -/

@[expose] public section

open Subgroup
namespace Erdos1160.Order12600

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev TwoMarks := (P : Sylow 2 B) × {t : P // t ≠ 1}

def Mark : ℕ → Type
  | 4 => Option (Sylow 2 B)
  | 5 => Sylow 5 B
  | 9 => Sylow 3 B
  | 11 => Sylow 5 B
  | 14 => Sylow 2 B
  | 19 => Sylow 3 B
  | 24 => Sylow 2 B
  | 29 => Sylow 5 B ⊕ TwoMarks
  | _ => Empty

instance (j : ℕ) : Finite (Mark j) := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp only [Mark] <;> infer_instance

noncomputable def row : ((j : ℕ) × Mark j) → Subgroup A
  | ⟨4,none⟩ => (⊥ : Subgroup C).prod ⊤
  | ⟨4,some P⟩ => (⊤ : Subgroup C).prod (normalizer (P : Set B))
  | ⟨5,P⟩ => (⊤ : Subgroup C).prod (normalizer ((show Sylow 5 B from P) : Set B))
  | ⟨9,P⟩ => (⊤ : Subgroup C).prod (normalizer ((show Sylow 3 B from P) : Set B))
  | ⟨11,P⟩ => (⊤ : Subgroup C).prod P.toSubgroup
  | ⟨14,P⟩ => (⊤ : Subgroup C).prod P.toSubgroup
  | ⟨19,P⟩ => (⊤ : Subgroup C).prod P.toSubgroup
  | ⟨24,P⟩ => (⊥ : Subgroup C).prod (normalizer ((show Sylow 2 B from P) : Set B))
  | ⟨29,Sum.inl P⟩ => (⊥ : Subgroup C).prod (normalizer (P : Set B))
  | ⟨29,Sum.inr ⟨_,t⟩⟩ => (⊤ : Subgroup C).prod (zpowers (t.val.val : B))
  | _ => ⊥

def width : ℕ → ℕ
  | 4 => 6
  | 5 => 6
  | 9 => 10
  | 11 => 6
  | 14 => 5
  | 19 => 10
  | 24 => 5
  | 29 => 21
  | _ => 0

theorem card_mark (j : ℕ) : Nat.card (Mark j) = width j := by
  classical
  let _ := Fintype.ofFinite (Sylow 2 B)
  have h2 := (sylow_two_data default).2.1
  have h3 := (sylow_three_data default).2.1
  have h5 := (sylow_five_data default).2.1
  have hm (P : Sylow 2 B) : Nat.card {t : P // t ≠ 1} = 3 := by
    have h := Nat.card_congr (Equiv.optionSubtypeNe (1 : P))
    rw [Finite.card_option] at h
    have hp : Nat.card P = 4 := (sylow_two_data P).1
    have hh := h.trans hp
    omega
  have ht : Nat.card TwoMarks = 15 := by
    rw [Nat.card_sigma]
    simp only [hm,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,← Nat.card_eq_fintype_card,h2]
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    simp only [Mark,width] <;> first
    | rw [Finite.card_option,h2]
    | exact h2
    | exact h3
    | exact h5
    | rw [Nat.card_sum,h5,ht]
    | simp

private theorem two_mark (K : Subgroup B) (hk : Nat.card K = 2) :
    ∃ u : TwoMarks, zpowers (u.2.val.val : B) = K := by
  obtain ⟨P,hp⟩ := (IsPGroup.of_card (p := 2) (show Nat.card K = 2^1 from hk)).exists_le_sylow
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (hk ▸ dvd_refl _)
  let t : P := ⟨z.val,hp z.property⟩
  have hne : t ≠ 1 := by
    intro h
    have he : z = 1 := Subtype.ext (show (t.val : B) = (1 : P).val from congrArg (fun x : P => x.val) h)
    rw [he,orderOf_one] at hz
    omega
  refine ⟨⟨P,t,hne⟩,eq_of_le_of_card_ge (zpowers_le.mpr z.property) ?_⟩
  change Nat.card K ≤ Nat.card (zpowers (z.val : B))
  rw [Nat.card_zpowers,Subgroup.orderOf_coe,hz,hk]

theorem covers (L : Subgroup A) (hn : L ≠ ⊤) (hi : L.index ≤ 41) :
    ∃ i : (j : ℕ) × Mark j, row i = L ∧ L.index = i.1+1 := by
  obtain ⟨K,h|h⟩ := product_cases L hi
  · have hd := card_B ▸ K.card_subgroup_dvd_card
    have he := L.index_eq_card_div
    rw [card_A, h, Nat.card_congr ((⊤ : Subgroup C).prodEquiv K).toEquiv,Nat.card_prod,card_top,card_C] at he
    rw [← h] at he
    have hproper : K ≠ ⊤ := by rintro rfl; exact hn (by simpa using h)
    have hb := proper_card_le K hproper
    have test : ∀ k ∈ (60 : ℕ).divisors, k ≤ 12 → 300 / (5*k) ≤ 41 → k = 12 ∨ k = 10 ∨ k = 6 ∨ k = 5 ∨ k = 4 ∨ k = 3 ∨ k = 2 := by decide +kernel
    rcases test _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hb (he ▸ hi) with hk | hk | hk | hk | hk | hk | hk
    · obtain ⟨P,hK⟩ := twelve_eq_normalizer K hk
      refine ⟨⟨4,some P⟩,?_,by exact he.trans (by rw [hk])⟩
      rw [h]
      rw [hK]
      rfl
    · obtain ⟨P,hK⟩ := half_normalizer (p := 5) K hk (by decide) (by rw [card_B]; decide +kernel) (fun P => (sylow_five_data P).2.2)
      refine ⟨⟨5,P⟩,?_,by exact he.trans (by rw [hk])⟩
      rw [h]
      rw [hK]
      rfl
    · obtain ⟨P,hK⟩ := half_normalizer (p := 3) K hk (by decide) (by rw [card_B]; decide +kernel) (fun P => (sylow_three_data P).2.2)
      refine ⟨⟨9,P⟩,?_,by exact he.trans (by rw [hk])⟩
      rw [h]
      rw [hK]
      rfl
    · let P : Sylow 5 B := Sylow.ofCard K (by rw [hk,card_B]; decide +kernel)
      refine ⟨⟨11,P⟩,?_,by exact he.trans (by rw [hk])⟩
      exact h.symm
    · let P : Sylow 2 B := Sylow.ofCard K (by rw [hk,card_B]; decide +kernel)
      refine ⟨⟨14,P⟩,?_,by exact he.trans (by rw [hk])⟩
      exact h.symm
    · let P : Sylow 3 B := Sylow.ofCard K (by rw [hk,card_B]; decide +kernel)
      refine ⟨⟨19,P⟩,?_,by exact he.trans (by rw [hk])⟩
      exact h.symm
    · obtain ⟨u,hK⟩ := two_mark K hk
      refine ⟨⟨29,Sum.inr u⟩,?_,by exact he.trans (by rw [hk])⟩
      rw [h]
      rw [← hK]
      rfl
  · have hd := card_B ▸ K.card_subgroup_dvd_card
    have he := L.index_eq_card_div
    rw [card_A, h, Nat.card_congr ((⊥ : Subgroup C).prodEquiv K).toEquiv,Nat.card_prod,card_bot,one_mul] at he
    rw [← h] at he
    have hb : Nat.card K ≤ 12 ∨ Nat.card K = 60 := by
      by_cases hkt : K = ⊤
      · right; rw [hkt,card_top,card_B]
      · exact Or.inl (proper_card_le K hkt)
    have test : ∀ k ∈ (60 : ℕ).divisors, (k ≤ 12 ∨ k = 60) → 300 / k ≤ 41 → k = 60 ∨ k = 12 ∨ k = 10 := by decide +kernel
    rcases test _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hb (he ▸ hi) with hk | hk | hk
    · have hK := eq_top_of_card_eq K (hk.trans card_B.symm)
      refine ⟨⟨4,none⟩,?_,by exact he.trans (by rw [hk])⟩
      rw [h]
      rw [hK]
      rfl
    · obtain ⟨P,hK⟩ := twelve_eq_normalizer K hk
      refine ⟨⟨24,P⟩,?_,by exact he.trans (by rw [hk])⟩
      rw [h]
      rw [hK]
      rfl
    · obtain ⟨P,hK⟩ := half_normalizer (p := 5) K hk (by decide) (by rw [card_B]; decide +kernel) (fun P => (sylow_five_data P).2.2)
      refine ⟨⟨29,Sum.inl P⟩,?_,by exact he.trans (by rw [hk])⟩
      rw [h]
      rw [hK]
      rfl

end Erdos1160.Order12600

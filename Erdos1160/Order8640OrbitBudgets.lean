module

public import Erdos1160.Order8640OrbitRows240
public import Erdos1160.Order8640OrbitRows540
import Erdos1160.IndexPrimeSubgroupMark
import Erdos1160.Order4536NormalizerMarks

/-! # Sizes of the two lists of orbit stabilizer marks at order 8640 -/

@[expose] public section

open Subgroup Erdos1160.WeightedCosets
namespace Erdos1160.Order8640

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem sum_parts {A : Type} [Group A] [Finite A] {p k b c : ℕ}
    (hc : Nat.card (Sylow p A) ≤ c) (hb : ∀ P : Sylow p A, Nat.card (Part P k) ≤ b) :
    Nat.card ((P : Sylow p A) × Part P k) ≤ c*b := by
  classical
  let := Fintype.ofFinite (Sylow p A)
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _P : Sylow p A, b := Finset.sum_le_sum (fun P _ => hb P)
    _ = Nat.card (Sylow p A) * b := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

private theorem half16 (V : Type) [Group V] [Finite V] (hV : Nat.card V = 16) :
    Nat.card {H : Subgroup V // Nat.card H = 8} ≤ 16 := by
  let f (H : {H : Subgroup V // Nat.card H = 8}) : {H : Subgroup V // H.index = 2} :=
    ⟨H.val, by rw [index_eq_card_div,hV,H.property]⟩
  exact (Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun T : {H : Subgroup V // H.index = 2} => T.val) h))).trans
    (card_index_prime_subgroups_le (p := 2) (a := 4) Nat.prime_two hV (by decide +kernel))

def width240 : ℕ → ℕ
  | 0 => 15
  | 1 => 240
  | 2 => 1
  | 3 => 960
  | 5 => 16
  | _ => 0

theorem card_rows240 (A : Type) [Group A] [Finite A] (hA : Nat.card A = 240) (j : ℕ) :
    Nat.card (Rows240.Mark A j) ≤ width240 j := by
  have h2 (P : Sylow 2 A) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 15) hA (by decide)
  have h3 (P : Sylow 3 A) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 80) hA (by decide)
  let U := Rows240.two A
  let V := Rows240.three A
  have hs : Nat.card (Sylow 2 A) ≤ 15 := Nat.le_of_dvd (by decide) ((h2 U).2 ▸ U.card_dvd_index)
  have hc := card_part_of_full V (h3 V).1
  rcases j with _ | _ | _ | _ | _ | _ | j
  · rw [Rows240.Mark, Nat.card_prod]
    exact Nat.mul_le_mul hc (sum_parts hs (fun P => card_part_of_full P (h2 P).1))
  · rw [Rows240.Mark, Nat.card_prod]
    exact Nat.mul_le_mul hc (sum_parts hs (fun P => half16 P (h2 P).1))
  · exact card_part_of_full U (h2 U).1
  · rw [Rows240.Mark, Nat.card_prod]
    exact Nat.mul_le_mul hc (sum_parts hs (fun P => Higman.card_simsSubgroups_exactOrder_le P (y := 4) (b := 2) (h2 P).1 (by decide)))
  · simp [Rows240.Mark,width240]
  · exact half16 U (h2 U).1
  · simp [Rows240.Mark,width240]

def width540 : ℕ → ℕ
  | 0 => 135
  | 1 => 2160
  | 2 => 18119393280
  | _ => 0

theorem card_rows540 (A : Type) [Group A] [Finite A] (hA : Nat.card A = 540) (j : ℕ) :
    Nat.card (Rows540.Mark A j) ≤ width540 j := by
  have h2 (P : Sylow 2 A) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 135) hA (by decide)
  have h3 (P : Sylow 3 A) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 20) hA (by decide)
  let U : Sylow 2 A := default
  let V := Rows540.three A
  have hs : Nat.card (Sylow 2 A) ≤ 135 := Nat.le_of_dvd (by decide) ((h2 U).2 ▸ U.card_dvd_index)
  have hc := card_part_of_full V (h3 V).1
  have hall (P : Sylow 2 A) : Nat.card (Part P 2) ≤ 16 := by
    apply (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (b := Nat.card (Subgroup P))
    exact (Order4536.card_subgroup_le_powerset P).trans_eq (by rw [(h2 P).1]; decide)
  have fall : Nat.card (Part V 9) ≤ 134217728 := by
    apply (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (b := Nat.card (Subgroup V))
    exact (Order4536.card_subgroup_le_powerset V).trans_eq (by rw [(h3 V).1]; decide)
  rcases j with _ | _ | _ | j
  · rw [Rows540.Mark,Nat.card_prod]
    exact Nat.mul_le_mul hc (sum_parts hs (fun P => card_part_of_full P (h2 P).1))
  · rw [Rows540.Mark,Nat.card_prod]
    exact Nat.mul_le_mul hc (sum_parts hs hall)
  · rw [Rows540.Mark,Nat.card_prod]
    exact Nat.mul_le_mul fall (sum_parts hs (fun P => card_part_of_full P (h2 P).1))
  · simp [Rows540.Mark,width540]

end Erdos1160.Order8640

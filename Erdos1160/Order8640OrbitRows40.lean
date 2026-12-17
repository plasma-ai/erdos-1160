module

public import Erdos1160.WeightedCosetSylowMarks
import Erdos1160.PrimeSubgroupGeneratorBudget
import Erdos1160.IndexPrimeSubgroupMark

/-! # Orbit stabilizers of a group of order 40 -/

@[expose] public section

open Subgroup Erdos1160.WeightedCosets
namespace Erdos1160.Order8640.Rows40

variable (A : Type) [Group A] [Finite A]
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable abbrev two := (default : Sylow 2 A)
noncomputable abbrev five := (default : Sylow 5 A)

noncomputable def Mark : ℕ → Type
  | 0 => Unit
  | 1 => Part (two A) 4 × ((V : Sylow 5 A) × Part V 5)
  | 3 => Part (two A) 2 × ((V : Sylow 5 A) × Part V 5)
  | 4 => Part (two A) 8
  | 7 => Part (five A) 5
  | 9 => Part (two A) 4
  | 19 => Part (two A) 2
  | 39 => Unit
  | _ => Empty

instance (j : ℕ) : Finite (Mark A j) := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp only [Mark] <;> infer_instance

noncomputable def row : ((j : ℕ) × Mark A j) → Subgroup A
  | ⟨0,_⟩ => ⊤
  | ⟨1,u⟩ => partMap (two A) u.1 ⊔ partMap u.2.1 u.2.2
  | ⟨3,u⟩ => partMap (two A) u.1 ⊔ partMap u.2.1 u.2.2
  | ⟨4,u⟩ => partMap (two A) u
  | ⟨7,u⟩ => partMap (five A) u
  | ⟨9,u⟩ => partMap (two A) u
  | ⟨19,u⟩ => partMap (two A) u
  | ⟨39,_⟩ => ⊥
  | _ => ⊥

theorem covers (hA : Nat.card A = 40) (K : Subgroup A) :
    ∃ (i : (j : ℕ) × Mark A j) (g : A), row A i = K.map (MulAut.conj g).toMonoidHom ∧ K.index = i.1+1 := by
  have hidx := K.index_eq_card_div
  rw [hA] at hidx
  have hd : Nat.card K ∣ 40 := hA ▸ K.card_subgroup_dvd_card
  have hr : ∀ k ∈ (40 : ℕ).divisors, k = 40 ∨ k = 20 ∨ k = 10 ∨ k = 8 ∨ k = 5 ∨ k = 4 ∨ k = 2 ∨ k = 1 := by decide
  rcases hr _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) with hk | hk | hk | hk | hk | hk | hk | hk
  · refine ⟨⟨0,()⟩,1,?_,by rw [hidx,hk]⟩
    change ⊤ = _
    rw [eq_top_of_card_eq K (hk.trans hA.symm)]; simp
  · obtain ⟨g,u,V,v,hgen⟩ := binary_parts (q := 5) (a := 2) (b := 1) (two A) K hk (by decide) (by decide) (by decide)
    exact ⟨⟨1,u,V,v⟩,g,hgen,by rw [hidx,hk]⟩
  · obtain ⟨g,u,V,v,hgen⟩ := binary_parts (q := 5) (a := 1) (b := 1) (two A) K hk (by decide) (by decide) (by decide)
    exact ⟨⟨3,u,V,v⟩,g,hgen,by rw [hidx,hk]⟩
  · obtain ⟨g,u,hgen⟩ := unary_part (a := 3) (two A) K hk
    exact ⟨⟨4,u⟩,g,hgen,by rw [hidx,hk]⟩
  · obtain ⟨g,u,hgen⟩ := unary_part (a := 1) (five A) K hk
    exact ⟨⟨7,u⟩,g,hgen,by rw [hidx,hk]⟩
  · obtain ⟨g,u,hgen⟩ := unary_part (a := 2) (two A) K hk
    exact ⟨⟨9,u⟩,g,hgen,by rw [hidx,hk]⟩
  · obtain ⟨g,u,hgen⟩ := unary_part (a := 1) (two A) K hk
    exact ⟨⟨19,u⟩,g,hgen,by rw [hidx,hk]⟩
  · refine ⟨⟨39,()⟩,1,?_,by rw [hidx,hk]⟩
    change ⊥ = _
    rw [Subgroup.card_eq_one.mp hk]; simp

def width : ℕ → ℕ
  | 0 => 1
  | 1 => 8
  | 3 => 8
  | 4 => 1
  | 7 => 1
  | 9 => 8
  | 19 => 8
  | 39 => 1
  | _ => 0

theorem mark_size (hA : Nat.card A = 40) (j : ℕ) : Nat.card (Mark A j) ≤ width j := by
  classical
  let P := two A
  let Q := five A
  have hp := sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 5) hA (by decide)
  have hPc : Nat.card P = 8 := hp.1
  have hq (V : Sylow 5 A) := sylow_card_index_of_card_eq_prime_pow_mul V (a := 1) (k := 8) hA (by decide)
  have hd := Q.card_dvd_index
  rw [(hq Q).2] at hd
  have ht : ∀ s ∈ (8 : ℕ).divisors, s ≡ 1 [MOD 5] → s = 1 := by decide
  have hq1 := ht _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) (card_sylow_modEq_one 5 A)
  let _ := Fintype.ofFinite (Sylow 5 A)
  have hsum : Nat.card ((V : Sylow 5 A) × Part V 5) ≤ 1 := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _V : Sylow 5 A, 1 := Finset.sum_le_sum (fun V _ => card_part_of_full V (hq V).1)
      _ = 1 := by simpa [Nat.card_eq_fintype_card] using hq1
  have hsmall : Nat.card (Part P 2) ≤ 8 := by
    have hh := (prime_subgroups_mul_pred_le P Nat.prime_two).trans
      (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun g : P => orderOf g = 2)))
    simpa using hh.trans hPc.le
  have hhalf : Nat.card (Part P 4) ≤ 8 := by
    let f (L : Part P 4) : {H : Subgroup P // H.index = 2} :=
      ⟨L.val,by rw [index_eq_card_div,hPc,L.property]⟩
    exact (Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext
      (congrArg (fun T : {H : Subgroup P // H.index = 2} => T.val) h))).trans
      (card_index_prime_subgroups_le (p := 2) (a := 3) Nat.prime_two hp.1 (by decide +kernel))
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp only [Mark,width] <;> first
    | rw [Nat.card_prod]; exact Nat.mul_le_mul hsmall hsum
    | rw [Nat.card_prod]; exact Nat.mul_le_mul hhalf hsum
    | exact hsmall
    | exact hhalf
    | exact card_part_of_full P hp.1
    | exact card_part_of_full Q (hq Q).1
    | simp

end Erdos1160.Order8640.Rows40

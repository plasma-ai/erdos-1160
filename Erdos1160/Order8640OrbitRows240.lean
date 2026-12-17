module

public import Erdos1160.WeightedCosetSylowMarks
import Erdos1160.Order4536NormalizerMarks

/-! # The orbit stabilizer marks for a subgroup of order 240 -/

@[expose] public section

open Subgroup MulAction Erdos1160.WeightedCosets
namespace Erdos1160.Order8640.Rows240

variable (A : Type) [Group A] [Finite A]

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable abbrev two := (default : Sylow 2 A)
noncomputable abbrev three := (default : Sylow 3 A)

noncomputable def Mark : ℕ → Type
  | 0 => Part (three A) 3 × ((V : Sylow 2 A) × Part V 16)
  | 1 => Part (three A) 3 × ((V : Sylow 2 A) × Part V 8)
  | 2 => Part (two A) 16
  | 3 => Part (three A) 3 × ((V : Sylow 2 A) × Part V 4)
  | 5 => Part (two A) 8
  | _ => Empty

instance (j : ℕ) : Finite (Mark A j) := by
  rcases j with _ | _ | _ | _ | _ | _ | j <;> simp only [Mark] <;> infer_instance

noncomputable def row : ((j : ℕ) × Mark A j) → Subgroup A
  | ⟨0,u⟩ => partMap (three A) u.1 ⊔ partMap u.2.1 u.2.2
  | ⟨1,u⟩ => partMap (three A) u.1 ⊔ partMap u.2.1 u.2.2
  | ⟨2,u⟩ => partMap (two A) u
  | ⟨3,u⟩ => partMap (three A) u.1 ⊔ partMap u.2.1 u.2.2
  | ⟨5,u⟩ => partMap (two A) u
  | ⟨j,u⟩ => by
    rcases j with _ | _ | _ | _ | _ | _ | j <;> first | contradiction | exact ⊥

theorem covers (hA : Nat.card A = 240) (K : Subgroup A) (h5 : ¬ 5 ∣ Nat.card K)
    (hi : K.index ≤ 35) :
    ∃ (i : (j : ℕ) × Mark A j) (g : A),
      row A i = K.map (MulAut.conj g).toMonoidHom ∧ K.index = 5*(i.1+1) := by
  have hidx := K.index_eq_card_div
  rw [hA] at hidx
  have hd : Nat.card K ∣ 240 := hA ▸ K.card_subgroup_dvd_card
  have hr : ∀ k ∈ (240 : ℕ).divisors, ¬ 5 ∣ k → 240/k ≤ 35 →
      k = 48 ∨ k = 24 ∨ k = 16 ∨ k = 12 ∨ k = 8 := by decide +kernel
  rcases hr _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) h5 (hidx ▸ hi) with hk | hk | hk | hk | hk
  · obtain ⟨g,u,V,v,hgen⟩ := binary_parts (q := 2) (a := 1) (b := 4) (three A) K hk
      (by decide) (by decide) (by decide)
    exact ⟨⟨0,u,V,v⟩,g,hgen,by rw [hidx,hk]; rfl⟩
  · obtain ⟨g,u,V,v,hgen⟩ := binary_parts (q := 2) (a := 1) (b := 3) (three A) K hk
      (by decide) (by decide) (by decide)
    exact ⟨⟨1,u,V,v⟩,g,hgen,by rw [hidx,hk]; rfl⟩
  · obtain ⟨g,u,hgen⟩ := unary_part (a := 4) (two A) K hk
    exact ⟨⟨2,u⟩,g,hgen,by rw [hidx,hk]; rfl⟩
  · obtain ⟨g,u,V,v,hgen⟩ := binary_parts (q := 2) (a := 1) (b := 2) (three A) K hk
      (by decide) (by decide) (by decide)
    exact ⟨⟨3,u,V,v⟩,g,hgen,by rw [hidx,hk]; rfl⟩
  · obtain ⟨g,u,hgen⟩ := unary_part (a := 3) (two A) K hk
    exact ⟨⟨5,u⟩,g,hgen,by rw [hidx,hk]; rfl⟩

end Erdos1160.Order8640.Rows240

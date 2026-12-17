module

public import Erdos1160.WeightedCosetSylowMarks
import Erdos1160.Order4536NormalizerMarks

/-! # The orbit stabilizer marks for a subgroup of order 540 -/

@[expose] public section

open Subgroup MulAction Erdos1160.WeightedCosets
namespace Erdos1160.Order8640.Rows540

variable (A : Type) [Group A] [Finite A]

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable abbrev three := (default : Sylow 3 A)

noncomputable def Mark : ℕ → Type
  | 0 => Part (three A) 27 × ((V : Sylow 2 A) × Part V 4)
  | 1 => Part (three A) 27 × ((V : Sylow 2 A) × Part V 2)
  | 2 => Part (three A) 9 × ((V : Sylow 2 A) × Part V 4)
  | _ => Empty

instance (j : ℕ) : Finite (Mark A j) := by
  rcases j with _ | _ | _ | j <;> simp only [Mark] <;> infer_instance

noncomputable def row : ((j : ℕ) × Mark A j) → Subgroup A
  | ⟨0,u⟩ => partMap (three A) u.1 ⊔ partMap u.2.1 u.2.2
  | ⟨1,u⟩ => partMap (three A) u.1 ⊔ partMap u.2.1 u.2.2
  | ⟨2,u⟩ => partMap (three A) u.1 ⊔ partMap u.2.1 u.2.2
  | ⟨j,u⟩ => by
    rcases j with _ | _ | _ | j <;> first | contradiction | exact ⊥

theorem covers (hA : Nat.card A = 540) (K : Subgroup A) (h5 : ¬ 5 ∣ Nat.card K)
    (hi : K.index ≤ 15) :
    ∃ (i : (j : ℕ) × Mark A j) (g : A),
      row A i = K.map (MulAut.conj g).toMonoidHom ∧ K.index = 5*(i.1+1) := by
  have hidx := K.index_eq_card_div
  rw [hA] at hidx
  have hd : Nat.card K ∣ 540 := hA ▸ K.card_subgroup_dvd_card
  have hr : ∀ k ∈ (540 : ℕ).divisors, ¬ 5 ∣ k → 540/k ≤ 15 →
      k = 108 ∨ k = 54 ∨ k = 36 := by decide +kernel
  rcases hr _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) h5 (hidx ▸ hi) with hk | hk | hk
  · obtain ⟨g,u,V,v,hgen⟩ := binary_parts (q := 2) (a := 3) (b := 2) (three A) K hk
      (by decide) (by decide) (by decide)
    exact ⟨⟨0,u,V,v⟩,g,hgen,by rw [hidx,hk]; rfl⟩
  · obtain ⟨g,u,V,v,hgen⟩ := binary_parts (q := 2) (a := 3) (b := 1) (three A) K hk
      (by decide) (by decide) (by decide)
    exact ⟨⟨1,u,V,v⟩,g,hgen,by rw [hidx,hk]; rfl⟩
  · obtain ⟨g,u,V,v,hgen⟩ := binary_parts (q := 2) (a := 2) (b := 2) (three A) K hk
      (by decide) (by decide) (by decide)
    exact ⟨⟨2,u,V,v⟩,g,hgen,by rw [hidx,hk]; rfl⟩

end Erdos1160.Order8640.Rows540

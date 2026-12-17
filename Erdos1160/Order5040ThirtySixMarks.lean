module

public import Erdos1160.Order5040FifteenCount
public import Erdos1160.Order5040ThirtySixAction
public import Erdos1160.HigmanSimsBoundedHomCount
import all Erdos1160.Order5040FifteenCount

/-! # Sylow five and Sylow two markings in degree thirty-six -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order5040

abbrev Ambient := Perm (Fin 36)
abbrev SevenMark (v : Ambient) := normalizer (zpowers v : Set Ambient)

noncomputable def fixedSylow {A : Type*} [Group A] (B : Subgroup A) (p : ℕ) : Subgroup A :=
  (default : Sylow p B).toSubgroup.map B.subtype

noncomputable abbrev FiveMark (v : Ambient) := fixedSylow (SevenMark v) 5
noncomputable abbrev BothMarks (v : Ambient) := SevenMark v ⊓ normalizer (FiveMark v : Set Ambient)
noncomputable abbrev TwoMark (v : Ambient) := fixedSylow (BothMarks v) 2

local instance order5040MarksPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance order5040MarksPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem fixedSylow_card {A : Type*} [Group A] [Finite A] (B : Subgroup A)
    {p : ℕ} [Fact p.Prime] : Nat.card (fixedSylow B p) = p ^ (Nat.card B).factorization p :=
  (card_map_of_injective B.subtype_injective).trans (default : Sylow p B).card_eq_multiplicity

theorem fixed_mark_sizes (v : Ambient) (hv : v.cycleType = Multiset.replicate 5 7) :
    Nat.card (FiveMark v) ≤ 5 ∧ (Nat.card (BothMarks v)).factorization 2 ≤ 4 := by
  have h := mark_card_dvd (by decide : 0 < 5) v hv
  change Nat.card (SevenMark v) ∣ 12101040 at h
  have aux (p : ℕ) := ((Nat.factorization_le_iff_dvd Nat.card_pos.ne' (by decide : 12101040 ≠ 0)).mpr h) p
  have hb : Nat.card (BothMarks v) ∣ 12101040 := (card_dvd_of_le (show BothMarks v ≤ SevenMark v from inf_le_left)).trans h
  constructor
  · rw [fixedSylow_card]
    exact (Nat.pow_le_pow_right (by decide : 0 < 5) (aux 5)).trans (by decide +kernel)
  · exact (((Nat.factorization_le_iff_dvd Nat.card_pos.ne' (by decide : 12101040 ≠ 0)).mpr hb) 2).trans (by decide +kernel)

theorem normalize_in_ambient {G A : Type*} [Group G] [Finite G] [Group A] [Finite A]
    {p : ℕ} [Fact p.Prime] (H : Subgroup G) (B : Subgroup A) (f : G →* A)
    (hHB : H.map f ≤ B) (U : Sylow p H) :
    ∃ m : B, let F := (MulAut.conj (m : A)).toMonoidHom.comp f
      (U.toSubgroup.map H.subtype).map F ≤ fixedSylow B p := by
  let j : H →* B := (f.comp H.subtype).codRestrict B fun h => hHB ⟨h, h.property, rfl⟩
  obtain ⟨V, hV⟩ := (U.isPGroup'.map j).exists_le_sylow
  let S : Sylow p B := default
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq B V S
  refine ⟨m, ?_⟩
  dsimp only
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  let y := MulAut.conj m (j u)
  have hy : y ∈ S := hm ▸ (show y ∈ m • V from ⟨j u, hV ⟨u, hu, rfl⟩, rfl⟩)
  exact ⟨y, hy, rfl⟩

theorem two_mark_count (v : Ambient) (hv : v.cycleType = Multiset.replicate 5 7) :
    Nat.card {K : Subgroup (TwoMark v) // Nat.card K = 4} ≤ 64 := by
  let n := (Nat.card (BothMarks v)).factorization 2
  have hc : Nat.card (TwoMark v) = 2 ^ n := fixedSylow_card _
  have hn : n ≤ 4 := (fixed_mark_sizes v hv).2
  by_cases h : 2 ≤ n
  · exact (Higman.card_simsSubgroups_exactOrder_le (TwoMark v) hc h).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 * (n - 2 + 1) ≤ 6 by omega))
  · let : IsEmpty {K : Subgroup (TwoMark v) // Nat.card K = 4} := ⟨fun K => by
      have he := K.val.card_le_card_group
      rw [K.property, hc] at he
      have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 1 by omega)
      omega⟩
    simp

end Erdos1160.Order5040

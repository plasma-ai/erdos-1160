module

public import Erdos1160.PrimeSylowElements
public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

@[expose] public section

open Equiv

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

local instance primeTwoSevenSolvable : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance primeSevenSevenSolvable : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem sylow_seven_count_cases {b : ℕ} (hb : b ≤ 4) (hG : Nat.card G = 2 ^ b * 7) :
    Nat.card (Sylow 7 G) = 1 ∨ (Nat.card (Sylow 7 G) = 8 ∧ 3 ≤ b) := by
  let P : Sylow 7 G := default
  have hD := P.card_dvd_index
  rw [(sylow_card_index_of_card_eq_two_pow_mul_prime P (by decide) hG).2] at hD
  obtain ⟨r,hr,he⟩ := Nat.dvd_prime_pow Nat.prime_two |>.1 hD
  have hr' : r ≤ 4 := hr.trans hb
  have hm := card_sylow_modEq_one 7 G
  rw [he] at hm ⊢
  interval_cases r <;> norm_num [Nat.ModEq] at hm <;> omega

private theorem solvable_of_card_fiftysix (hG : Nat.card G = 56) : Group.IsSolvable G := by
  have hG' : Nat.card G = 2 ^ 3 * 7 := hG
  rcases sylow_seven_count_cases (by decide) hG' with hs | ⟨hs,_⟩
  · exact isSolvable_of_card_two_pow_mul_of_card_sylow_eq_one (by decide) hG' hs
  let Q := {x : G | orderOf x ≠ 7}
  have hQ : Q.ncard ≤ 8 := card_orderOf_ne_seven_le_of_card_eq_fiftySix hG hs
  have htwo (P : Sylow 2 G) := sylow_card_index_of_card_eq_prime_pow_mul P hG' (by decide)
  have hident (P : Sylow 2 G) : (P : Set G) = Q := by
    have hP : (P : Set G).ncard = 8 := (htwo P).1
    apply Set.eq_of_subset_of_ncard_le _ (hP ▸ hQ)
    intro x hx
    have hdiv := (P : Subgroup G).orderOf_dvd_natCard hx
    rw [(htwo P).1] at hdiv
    intro hx'
    exact (by decide : ¬ 7 ∣ 2 ^ 3) (hx' ▸ hdiv)
  let : Subsingleton (Sylow 2 G) := ⟨fun P R => Sylow.ext (SetLike.coe_injective ((hident P).trans (hident R).symm))⟩
  let P : Sylow 2 G := default
  let : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
  exact isSolvable_of_normal_sylow_of_index_eq_prime_pow P (by simpa using (htwo P).2 : (P : Subgroup G).index = 7 ^ 1)

omit [Finite G] in
private theorem sign_kernel_card_fiftysix (f : G →* Perm (Fin 7)) (hf : Function.Injective f)
    (hG : Nat.card G = 112) : Nat.card (Perm.sign.comp f).ker = 56 := by
  let sign := Perm.sign.comp f
  let kerToAlt : sign.ker →* alternatingGroup (Fin 7) :=
    (f.comp sign.ker.subtype).codRestrict _ fun g => Perm.mem_alternatingGroup.mpr g.property
  have hinj : Function.Injective kerToAlt := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  have hd := Subgroup.card_dvd_of_injective kerToAlt hinj
  rw [nat_card_alternatingGroup, Nat.card_fin] at hd
  have hr : Nat.card sign.range ≤ 2 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units_int] using (sign.range.card_le_card_group)
  have hpos : 0 < Nat.card sign.range := Nat.card_pos
  have hprod := sign.ker.card_mul_index
  rw [Subgroup.index_ker sign, hG] at hprod
  have hc : Nat.card sign.range = 1 ∨ Nat.card sign.range = 2 := by omega
  rcases hc with hc | hc
  · rw [hc, mul_one] at hprod
    rw [hprod] at hd
    exact ((by decide : ¬112 ∣ (7:ℕ).factorial / 2) hd).elim
  · rw [hc] at hprod
    change Nat.card sign.ker = 56
    omega

/-- A group with odd part seven that acts faithfully on seven labels is solvable. -/
theorem isSolvable_of_card_two_pow_mul_seven {b : ℕ}
    (f : G →* Perm (Fin 7)) (hf : Function.Injective f)
    (hG : Nat.card G = 2 ^ b * 7) : Group.IsSolvable G := by
  have hd := Subgroup.card_dvd_of_injective f hf
  rw [hG, Nat.card_perm, Nat.card_fin] at hd
  have hb : b ≤ 4 := by
    by_contra! h
    have hpow : 2 ^ 5 ∣ 2 ^ b := pow_dvd_pow _ (by omega)
    exact (by decide : ¬ 2 ^ 5 ∣ (7:ℕ).factorial) (hpow.trans ((dvd_mul_right _ _).trans hd))
  rcases sylow_seven_count_cases hb hG with hs | ⟨_,hs⟩
  · exact isSolvable_of_card_two_pow_mul_of_card_sylow_eq_one (by decide) hG hs
  have he : b = 3 ∨ b = 4 := by omega
  rcases he with rfl | rfl
  · exact solvable_of_card_fiftysix hG
  · have hK := sign_kernel_card_fiftysix f hf hG
    let sign := Perm.sign.comp f
    let : Group.IsSolvable sign.ker := solvable_of_card_fiftysix hK
    exact Group.isSolvable_of_ker_le_range sign.ker.subtype sign (by simp)

/-- info: 'Erdos1160.isSolvable_of_card_two_pow_mul_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isSolvable_of_card_two_pow_mul_seven

end Erdos1160

module

public import Erdos1160.DegreeThreeTrace
public import Erdos1160.SmallSylowAction
import Erdos1160.CrossSylowNormalizerAction
import all Erdos1160.Order3960RadicalQuotients

/-!
# A large Sylow three-subgroup rules out a character of degree three

On a subgroup of order nine and exponent three, such a character
would vanish off the identity. Its average would be one third, contrary
to the integrality of the dimension of the fixed space.
-/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

theorem no_degree_three_of_sylow {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (P : Sylow 3 G) (hsmall : P.index < Nat.card P)
    (χ : Irr G) (hne : χ ≠ Irr.one) : χ.degreeNat ≠ 3 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hi := Nat.pos_of_ne_zero P.toSubgroup.index_ne_zero_of_finite
  have hpos : 1 < Nat.card P := lt_of_le_of_lt hi hsmall
  have hdiv : 3 ∣ Nat.card G := by
    obtain ⟨a, ha⟩ := P.isPGroup'.exists_card_eq
    change Nat.card P = 3 ^ a at ha
    apply dvd_trans _ P.toSubgroup.card_subgroup_dvd_card
    cases a with
    | zero => rw [ha, pow_zero] at hpos; omega
    | succ a => rw [ha, pow_succ]; exact dvd_mul_left _ _
  obtain ⟨hr, hrpos, _⟩ := cross_sylow_count P hdiv hns rfl
  have hlt := (Nat.le_of_dvd hi (Nat.mem_divisors.mp hr).1).trans_lt hsmall
  obtain ⟨H, _, _, f, hH, hpow, hk⟩ :=
    small_action_plane P (injective_sylow_action_of_simple hrpos) hlt hpos
  let : Fintype H := Fintype.ofFinite _
  intro hd
  have hs : ∑ a : H, χ (f a) = 3 := by
    rw [sum_eq_single (1 : H), map_one, Irr.degreeNat_spec, hd]
    · norm_num
    · intro a _ ha
      exact degree_three_trace hns χ hne hd _ (hpow a) (fun h => ha (hk a h))
    · simp
  have h := Klein.fixedRank_sum χ f
  rw [hs, hH] at h
  have he : (3 : ℂ) = (3 ^ 2 : ℂ) * (Klein.fixedRank χ f : ℂ) := by
    push_cast at h
    rw [← h]
    norm_num
  have hb : 3 = 3 ^ 2 * Klein.fixedRank χ f := by exact_mod_cast he
  omega

end Erdos1160.CharacterRows

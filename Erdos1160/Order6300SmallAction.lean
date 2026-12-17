module

public import Erdos1160.Order6300Generation
public import Erdos1160.PrimePowerOneGeneratorCount
public import Erdos1160.IndexFiveMarkedSimpleCounts
import all Erdos1160.SmallProperSylowFiveSquare

@[expose] public section

open Subgroup Equiv Finset

namespace Erdos1160.SeedThirteen

def Order6300SmallAction (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ ∃ f : G →* Perm (Fin 21), Function.Injective f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem order6300_small_action_of_shared_five (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6300)
    {P Q : Sylow 5 G} (hne : P ≠ Q) (hn : P.toSubgroup ⊓ Q.toSubgroup ≠ ⊥) : Order6300SmallAction G := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hP (T : Sylow 5 G) : Nat.card T = 25 := (sylow_card_index_of_card_eq_prime_pow_mul T
    (a := 2) (k := 252) hG (by decide)).1
  let L := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (L : Set G)
  have hle (T : Sylow 5 G) (hle : L ≤ T) : T.toSubgroup ≤ H := by
    let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP T)
    exact (le_centralizer_iff.mp (hle.trans (Subgroup.le_centralizer (H := T.toSubgroup)))).trans
      (centralizer_le_normalizer _)
  have hPH := hle P inf_le_left
  have htop : H ≠ ⊤ := by
    intro he
    let : L.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with hb | ht
    · exact hn hb
    · have hs : Nat.card L ≤ Nat.card P := card_le_of_le inf_le_left
      rw [ht, card_top, hG, hP] at hs
      omega
  have hlarge : 275 ≤ Nat.card H := by
    by_contra! hh
    exact hne (sylow_five_eq_in_small_subgroup hh (hP P) hPH (hle Q inf_le_right))
  have h25 : 25 ∣ Nat.card H := hP P ▸ card_dvd_of_le hPH
  have hbound := (Nat.mul_le_mul_right H.index hlarge).trans_eq (H.card_mul_index.trans hG)
  have hcard := H.card_mul_index.trans hG
  obtain ⟨a, ha⟩ := h25
  rw [ha, Nat.mul_assoc] at hcard
  have hd : H.index ∣ 252 := ⟨a, (show a * H.index = 252 by omega).symm.trans (Nat.mul_comm _ _)⟩
  have hh : ∀ i ∈ socleFactoredDivisors 252, i ≤ 22 → i ≤ 21 := by decide +kernel
  have hi := hh _ (socleFactoredDivisors_eq 252 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) (by omega)
  exact ⟨inferInstance, exists_embedding_perm_of_le hi (exists_embedding_of_simple_subgroup_index H htop rfl)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order6300_small_action_le : gWith Order6300SmallAction 6300 ≤ 120556501292704089600 := by
  have h4 (S : Sylow 5 (Perm (Fin 21))) : Nat.card S = 5 ^ 4 := by
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hh : Nat.card (Perm (Fin 21)) = 5 ^ 4 * 81745507474735104 := by rw [Nat.card_perm, Nat.card_fin]; decide +kernel
    exact (sylow_card_index_of_card_eq_prime_pow_mul S hh (by decide +kernel)).1
  have h2 (T : Type) [Group T] [Finite T] (hT : Nat.card T = 5 ^ 2) :
      Nat.card {U : Subgroup T // Nat.card U = 5 ^ 2} ≤ 1 := card_subgroups_full_order_le_one T hT
  have h3 := card_subgroups_prime_power_step_le (a := 2) Nat.prime_five (by decide : 2 ≤ 2) (by decide +kernel) h2
  have hm := card_subgroups_prime_power_step_le (a := 3) Nat.prime_five (by decide : 2 ≤ 3) (by decide +kernel) h3
  have hx : Nat.card {z : Perm (Fin 21) // orderOf z = 7} ≤ 24928970490633600 := by
    have h := card_prime_order_permutations_le_type_sum (d := 21) Nat.prime_seven
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_le_prime_power_marks_one_generator (A := Perm (Fin 21)) (p := 5) (q := 7) (u := 25)
    (B := 156 * 31) Order6300SmallAction Nat.prime_five Nat.prime_seven (by decide)
    (fun S => hm _ (h4 S)) ?_ (fun _ _ h => h.2)).trans
  · exact (Nat.mul_le_mul_left _ hx).trans_eq (by decide)
  · intro G hG hF P
    let : IsSimpleGroup G := hF.1
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact ⟨(sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 252) hG (by decide)).1,
      order6300_sylow_five_join_seven_eq_top G hG P⟩

end Erdos1160.SeedThirteen

module

public import Erdos1160.FourSylowThree
public import Erdos1160.NormalPrimeCoreCharacteristic
public import Erdos1160.OrderOneHundredSixtyEightNormalizer
public import Erdos1160.OrderSevenOddInverter
import Erdos1160.External.Burnside.Burnside

/-!
# A faithful Sylow seven action for nonsolvable groups of odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

open Equiv

variable {Q : Type*} [Group Q] [Finite Q]

local instance nonsolvableOddTwentyOnePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance nonsolvableOddTwentyOnePrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance nonsolvableOddTwentyOnePrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem sylow_seven_card_index_of_nonsolvable_odd_twenty_one
    {u : ℕ} (P : Sylow 7 Q) (hQ : Nat.card Q = 2 ^ u * 21) :
    Nat.card P = 7 ∧ P.index = 3 * 2 ^ u := by
  have hnd : ¬ 7 ∣ 3 * 2 ^ u := by
    intro h
    rcases Nat.prime_seven.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 7 ∣ 3) h
    · exact (by decide : ¬ 7 ∣ 2) (Nat.prime_seven.dvd_of_dvd_pow h)
  have hQ' : Nat.card Q = 7 ^ 1 * (3 * 2 ^ u) := by
    simpa only [pow_one, show (21 : ℕ) = 7 * 3 by decide, mul_comm, mul_left_comm, mul_assoc]
      using hQ
  simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul P hQ' hnd

private theorem three_le_exponent_of_eight_sylow_seven
    {u : ℕ} (P : Sylow 7 Q) (hQ : Nat.card Q = 2 ^ u * 21)
    (hn7 : Nat.card (Sylow 7 Q) = 8) : 3 ≤ u := by
  have hd : (2 : ℕ) ^ 3 ∣ 3 * 2 ^ u := by
    rw [show (2 : ℕ) ^ 3 = 8 by decide, ← hn7,
      ← (sylow_seven_card_index_of_nonsolvable_odd_twenty_one P hQ).2]
    exact P.card_dvd_index
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((by decide : (2 ^ 3 : ℕ).Coprime 3).dvd_of_dvd_mul_left hd)

/-- The action on the eight Sylow seven subgroups is faithful in the
nonsolvable case with trivial normal binary core. -/
theorem faithful_sylow_seven_action_of_card_two_pow_mul_twenty_one
    {u : ℕ} (hQ : Nat.card Q = 2 ^ u * 21) (hn7 : Nat.card (Sylow 7 Q) = 8)
    (hNS : ¬ Group.IsSolvable Q)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    Function.Injective (MulAction.toPermHom Q (Sylow 7 Q)) := by
  let f := MulAction.toPermHom Q (Sylow 7 Q)
  let K := f.ker
  apply (MonoidHom.ker_eq_bot_iff f).mp
  change K = ⊥
  have h7 : ¬ 7 ∣ Nat.card K :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime
      (fun P => (sylow_seven_card_index_of_nonsolvable_odd_twenty_one P hQ).1)
      (by rw [hn7]; decide)
  have hdiv : Nat.card K ∣ (2 ^ u * 3) * 7 := by
    rw [mul_assoc, show (3 : ℕ) * 7 = 21 by decide, ← hQ]
    exact K.card_subgroup_dvd_card
  have hdiv' : Nat.card K ∣ 2 ^ u * 3 :=
    (Nat.prime_seven.coprime_iff_not_dvd.mpr h7).symm.dvd_of_dvd_mul_right hdiv
  obtain ⟨x, c, hx, hc, hK⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv'
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  rcases (Nat.dvd_prime Nat.prime_three).mp hc with rfl | rfl
  · exact hcore K inferInstance (IsPGroup.of_card (n := b) (by simpa only [mul_one] using hK))
  · have hmul := K.card_eq_card_quotient_mul_card_subgroup
    rw [hQ, hK] at hmul
    have hprod : (2 ^ (u - b) * 7) * (2 ^ b * 3) = 2 ^ u * 21 := by
      calc
        _ = (2 ^ (u - b) * 2 ^ b) * (7 * 3) := by ac_rfl
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hb]
    have hquot : Nat.card (Q ⧸ K) = 2 ^ (u - b) * 7 :=
      Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by decide : 0 < 3))
        (hmul.symm.trans hprod.symm)
    let : Group.IsSolvable K := burnside_solvable (p := 2) (q := 3) (a := b) (b := 1)
      (by simpa only [pow_one] using hK)
    let : Group.IsSolvable (Q ⧸ K) := burnside_solvable (p := 2) (q := 7)
      (a := u - b) (b := 1) (by simpa only [pow_one] using hquot)
    exact (hNS (Group.isSolvable_of_subgroup_quotient K)).elim

private theorem exists_sylow_seven_normalizer_perm_model
    {u : ℕ} (P : Sylow 7 Q) (hQ : Nat.card Q = 2 ^ u * 21)
    (hn7 : Nat.card (Sylow 7 Q) = 8) (hNS : ¬ Group.IsSolvable Q)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    ∃ f : Q →* Perm (Fin 8), Function.Injective f ∧
      Nat.card ((Subgroup.normalizer (P : Set Q)).map f) = 2 ^ (u - 3) * 21 ∧
      Nat.card (P.toSubgroup.map f) = 7 ∧
      (Subgroup.normalizer (P : Set Q)).map f ≤
        Subgroup.normalizer (P.toSubgroup.map f : Set (Perm (Fin 8))) := by
  let e : Sylow 7 Q ≃ Fin 8 := (Finite.equivFin _).trans (finCongr hn7)
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q (Sylow 7 Q))
  have hf : Function.Injective f :=
    e.permCongrHom.injective.comp (faithful_sylow_seven_action_of_card_two_pow_mul_twenty_one hQ hn7 hNS hcore)
  let M := Subgroup.normalizer (P : Set Q)
  have hidx : M.index = 8 := P.card_eq_index_normalizer.symm.trans hn7
  have hmul := M.card_mul_index
  rw [hidx, hQ] at hmul
  have hprod : (2 ^ (u - 3) * 21) * 8 = 2 ^ u * 21 := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, mul_right_comm, ← pow_add,
      Nat.sub_add_cancel (three_le_exponent_of_eight_sylow_seven P hQ hn7)]
  have hM : Nat.card M = 2 ^ (u - 3) * 21 :=
    Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) (hmul.trans hprod.symm)
  exact ⟨f, hf, (Subgroup.card_map_of_injective hf).trans hM,
    (Subgroup.card_map_of_injective hf).trans
      (sylow_seven_card_index_of_nonsolvable_odd_twenty_one P hQ).1,
    Subgroup.le_normalizer_map f⟩

/-- A nonsolvable binary-core-free group of odd part twenty-one with
eight Sylow seven subgroups has order `168` or `336`. -/
theorem core_exponent_eq_three_or_four_of_eight_sylow_seven
    {u : ℕ} (hQ : Nat.card Q = 2 ^ u * 21) (hn7 : Nat.card (Sylow 7 Q) = 8)
    (hNS : ¬ Group.IsSolvable Q)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    u = 3 ∨ u = 4 := by
  let P : Sylow 7 Q := Classical.choice inferInstance
  obtain ⟨f, _, hM, hC, hle⟩ := exists_sylow_seven_normalizer_perm_model P hQ hn7 hNS hcore
  have hlower : 3 ≤ u := three_le_exponent_of_eight_sylow_seven P hQ hn7
  have hbound := (Subgroup.card_le_of_le hle).trans
    (card_normalizer_order_seven_perm_eight_le (P.toSubgroup.map f) hC)
  rw [hM] at hbound
  have hp : (2 : ℕ) ^ (u - 3) ≤ 2 ^ 1 := by omega
  have hu : u - 3 ≤ 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  omega

private theorem card_sylow_seven_of_sign_kernel
    {u : ℕ} (s : Q →* ℤˣ) (hQ : Nat.card Q = 2 ^ u * 21)
    (hn7 : Nat.card (Sylow 7 Q) = 8) :
    Nat.card (Sylow 7 s.ker) = 8 := by
  have hmem (P : Sylow 7 Q) : P.toSubgroup ≤ s.ker := by
    intro x hx
    let z : P := ⟨x, hx⟩
    have hz : z ^ 7 = 1 := by
      have hP := (sylow_seven_card_index_of_nonsolvable_odd_twenty_one P hQ).1
      exact Eq.mp (congrArg (fun k : ℕ => z ^ k = 1) hP) pow_card_eq_one'
    have hxs : s x ^ 7 = 1 := by
      have h := congrArg s (show x ^ 7 = 1 from congrArg Subtype.val hz)
      rwa [map_pow, map_one] at h
    rcases Int.units_eq_one_or (s x) with h | h
    · exact MonoidHom.mem_ker.mpr h
    · rw [h] at hxs
      exact ((by decide : (-1 : ℤˣ) ^ 7 ≠ 1) hxs).elim
  let i (P : Sylow 7 Q) : Sylow 7 s.ker := P.subtype (hmem P)
  have hi : Function.Injective i := fun _ _ h => Sylow.subtype_injective h
  have hs : Function.Surjective i := by
    intro S
    obtain ⟨P, hP⟩ := S.exists_comap_subtype_eq
    exact ⟨P, Sylow.ext hP⟩
  exact (Nat.card_congr (Equiv.ofBijective i ⟨hi, hs⟩)).symm.trans hn7

/-- In the order-`336` branch the sign kernel has order `168` and
retains nonsolvability, eight Sylow seven subgroups, and trivial normal
binary core. -/
theorem exists_sign_kernel_order_one_hundred_sixty_eight_of_card_three_hundred_thirty_six
    (hQ : Nat.card Q = 336) (hn7 : Nat.card (Sylow 7 Q) = 8)
    (hNS : ¬ Group.IsSolvable Q)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    ∃ K : Subgroup Q, K.Normal ∧ K.index = 2 ∧ Nat.card K = 168 ∧
      Nat.card (Sylow 7 K) = 8 ∧ ¬ Group.IsSolvable K ∧
      (∀ N : Subgroup K, N.Normal → IsPGroup 2 N → N = ⊥) ∧
      ∃ f : Q →* Perm (Fin 8), Function.Injective f ∧ K = (Perm.sign.comp f).ker := by
  classical
  let P : Sylow 7 Q := Classical.choice inferInstance
  have hQ' : Nat.card Q = 2 ^ 4 * 21 := hQ
  obtain ⟨f, hf, hM, hC, hle⟩ := exists_sylow_seven_normalizer_perm_model P hQ' hn7 hNS hcore
  let M := Subgroup.normalizer (P : Set Q)
  let C := P.toSubgroup.map f
  have hEq : M.map f = Subgroup.normalizer (C : Set (Perm (Fin 8))) :=
    Subgroup.eq_of_le_of_card_ge hle ((card_normalizer_order_seven_perm_eight_le C hC).trans hM.symm.le)
  obtain ⟨r, hr, hsign⟩ := exists_odd_mem_normalizer_order_seven_perm_eight C hC
  have hr' : r ∈ M.map f := hEq.symm ▸ hr
  obtain ⟨x, _, rfl⟩ := Subgroup.mem_map.mp hr'
  let s := Perm.sign.comp f
  have hs : Function.Surjective s := by
    intro a
    rcases Int.units_eq_one_or a with ha | ha
    · exact ⟨1, (map_one s).trans ha.symm⟩
    · exact ⟨x, hsign.trans ha.symm⟩
  let K := s.ker
  have hidx : K.index = 2 := by
    change s.ker.index = 2
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  have hcard : Nat.card K = 168 := by
    have h := K.card_mul_index
    rw [hidx, hQ] at h
    omega
  have hKNS : ¬ Group.IsSolvable K := by
    intro h
    let : Group.IsSolvable K := h
    have hQK : Nat.card (Q ⧸ K) = 2 ^ 1 := K.index_eq_card.symm.trans hidx
    let : Group.IsNilpotent (Q ⧸ K) := (IsPGroup.of_card hQK).isNilpotent
    exact hNS (Group.isSolvable_of_subgroup_quotient K)
  exact ⟨K, inferInstance, hidx, hcard, card_sylow_seven_of_sign_kernel s hQ' hn7,
    hKNS, fun N hN hNtwo => by
      let : N.Normal := hN
      exact no_normal_p_subgroup_of_normal_subgroup K hcore N hNtwo,
    f, hf, rfl⟩

end Erdos1160

/-- info: 'Erdos1160.faithful_sylow_seven_action_of_card_two_pow_mul_twenty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.faithful_sylow_seven_action_of_card_two_pow_mul_twenty_one

/-- info: 'Erdos1160.core_exponent_eq_three_or_four_of_eight_sylow_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.core_exponent_eq_three_or_four_of_eight_sylow_seven

/-- info: 'Erdos1160.exists_sign_kernel_order_one_hundred_sixty_eight_of_card_three_hundred_thirty_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_sign_kernel_order_one_hundred_sixty_eight_of_card_three_hundred_thirty_six

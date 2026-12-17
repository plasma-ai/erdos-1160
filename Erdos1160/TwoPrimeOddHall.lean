module

public import Erdos1160.SylowCore
import Mathlib.Data.ZMod.Basic

/-!
# Hall subgroups from a Sylow congruence at odd part pq
-/

@[expose] public section

namespace Erdos1160

/-- A modular power that kills two but not the other factor excludes
that factor from every power-of-two residue congruent to one. -/
theorem mul_two_pow_mod_ne_one_of_pow {p q m : ℕ} (hq : 1 < q)
    (htwo : (2 : ZMod q) ^ m = 1) (hp : (p : ZMod q) ^ m ≠ 1) (j : ℕ) :
    (p * 2 ^ j) % q ≠ 1 := by
  intro h
  have hmod : p * 2 ^ j ≡ 1 [MOD q] := by
    change (p * 2 ^ j) % q = 1 % q
    rw [Nat.mod_eq_of_lt hq]
    exact h
  have hcast : (p : ZMod q) * 2 ^ j = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (p * 2 ^ j) 1 q).mpr hmod
  have hpow : ((2 : ZMod q) ^ j) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm j m, pow_mul, htwo, one_pow]
  exact hp (by
    simpa only [mul_pow, hpow, mul_one, one_pow] using congrArg (fun x : ZMod q => x ^ m) hcast)

variable {G : Type*} [Group G] [Finite G]
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem sylow_second_prime_card_index_of_card_two_pow_mul_prime_mul_prime
    {u : ℕ} (hpq : p ≠ q) (hq2 : q ≠ 2) (P : Sylow q G)
    (hG : Nat.card G = 2 ^ u * (p * q)) :
    Nat.card P = q ∧ P.index = p * 2 ^ u := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hnd : ¬ q ∣ p * 2 ^ u := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact hpq (((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one).symm
    · exact hq2 (((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one)
  have hG' : Nat.card G = q ^ 1 * (p * 2 ^ u) := by
    simpa only [pow_one, mul_comm, mul_left_comm, mul_assoc] using hG
  simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul P hG' hnd

/-- If no residue of the form `p * 2^j` is one modulo `q`, the number
of Sylow `q` subgroups is a power of two. -/
theorem card_sylow_eq_two_pow_of_card_two_pow_mul_prime_mul_prime
    {u : ℕ} (hpq : p ≠ q) (hq2 : q ≠ 2) (hNoMixed : ∀ j : ℕ, (p * 2 ^ j) % q ≠ 1)
    (hG : Nat.card G = 2 ^ u * (p * q)) :
    ∃ v ≤ u, Nat.card (Sylow q G) = 2 ^ v := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  let P : Sylow q G := Classical.choice inferInstance
  have hdiv : Nat.card (Sylow q G) ∣ p * 2 ^ u :=
    (sylow_second_prime_card_index_of_card_two_pow_mul_prime_mul_prime hpq hq2 P hG).2 ▸ P.card_dvd_index
  have hmod : Nat.card (Sylow q G) % q = 1 := by
    have h := card_sylow_modEq_one (G := G) (p := q)
    change Nat.card (Sylow q G) % q = 1 % q at h
    rwa [Nat.mod_eq_of_lt hq.one_lt] at h
  obtain ⟨d, e, hd, he, hcount⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  obtain ⟨v, hvle, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp he
  rcases (Nat.dvd_prime hp).mp hd with hd | hd
  · rw [hd, one_mul, hv] at hcount
    exact ⟨v, hvle, hcount⟩
  · exact (hNoMixed v (by simpa only [hcount, hd, hv] using hmod)).elim

/-- Under this congruence condition, the normalizer of a Sylow `q`
subgroup retains the factor `p * q` in its order. -/
theorem exists_card_normalizer_sylow_of_card_two_pow_mul_prime_mul_prime
    {u : ℕ} (hpq : p ≠ q) (hq2 : q ≠ 2) (hNoMixed : ∀ j : ℕ, (p * 2 ^ j) % q ≠ 1)
    (P : Sylow q G) (hG : Nat.card G = 2 ^ u * (p * q)) :
    ∃ v ≤ u, Nat.card (Sylow q G) = 2 ^ v ∧
      Nat.card (Subgroup.normalizer (P : Set G)) = 2 ^ (u - v) * (p * q) := by
  obtain ⟨v, hv, hcount⟩ := card_sylow_eq_two_pow_of_card_two_pow_mul_prime_mul_prime hpq hq2 hNoMixed hG
  let M := Subgroup.normalizer (P : Set G)
  have hidx : M.index = 2 ^ v := P.card_eq_index_normalizer.symm.trans hcount
  have hmul := M.card_mul_index
  rw [hidx, hG] at hmul
  have hprod : (2 ^ (u - v) * (p * q)) * 2 ^ v = 2 ^ u * (p * q) := by
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hv]
  exact ⟨v, hv, hcount, Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) _)
    (hmul.trans hprod.symm)⟩

/-- Under the congruence condition, every Sylow `q` subgroup lies in
a subgroup of order `p * q` inside its normalizer. -/
theorem exists_subgroup_card_prime_mul_prime_le_normalizer_of_card_two_pow_mul_prime_mul_prime
    {u : ℕ} (hpq : p ≠ q) (hq2 : q ≠ 2) (hNoMixed : ∀ j : ℕ, (p * 2 ^ j) % q ≠ 1)
    (P : Sylow q G) (hG : Nat.card G = 2 ^ u * (p * q)) :
    ∃ H : Subgroup G, Nat.card H = p * q ∧ P.toSubgroup ≤ H ∧
      H ≤ Subgroup.normalizer (P : Set G) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  let M := Subgroup.normalizer (P : Set G)
  have hPM : P.toSubgroup ≤ M := Subgroup.le_normalizer
  let R := P.toSubgroup.subgroupOf M
  let : R.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hPM).mpr le_rfl
  have hR : Nat.card R = q :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPM).toEquiv).trans
      (sylow_second_prime_card_index_of_card_two_pow_mul_prime_mul_prime hpq hq2 P hG).1
  obtain ⟨v, _, _, hM⟩ :=
    exists_card_normalizer_sylow_of_card_two_pow_mul_prime_mul_prime hpq hq2 hNoMixed P hG
  have hpd : p ∣ Nat.card M := by
    rw [hM]
    exact (dvd_mul_right p q).trans (dvd_mul_left _ _)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := M) p hpd
  let T := Subgroup.zpowers x
  have hT : Nat.card T = p := (Nat.card_zpowers x).trans hx
  have hdisj : Disjoint R T := Subgroup.disjoint_of_coprime_natCard (by
    rw [hR, hT]
    exact hq.coprime_iff_not_dvd.mpr fun h =>
      hpq (((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one).symm)
  let K := R ⊔ T
  have hidx : R.relIndex K = p := by
    change R.relIndex (R ⊔ T) = p
    rw [Subgroup.relIndex_sup_left, Subgroup.relIndex,
      Subgroup.subgroupOf_eq_bot.mpr hdisj, Subgroup.index_bot, hT]
  have hK : Nat.card K = p * q := by
    have hc := R.relIndex_mul_card K
    rw [hidx, inf_of_le_left (show R ≤ K from le_sup_left), hR] at hc
    exact hc.symm
  refine ⟨K.map M.subtype, (Subgroup.card_map_of_injective M.subtype_injective).trans hK,
    ?_, Subgroup.map_subtype_le _⟩
  calc
    P.toSubgroup = R.map M.subtype := (Subgroup.map_subgroupOf_eq_of_le hPM).symm
    _ ≤ K.map M.subtype := Subgroup.map_mono le_sup_left

/-- A group of order `2^u * (p*q)` under the Sylow congruence condition
has a subgroup of order `p*q`. -/
theorem exists_subgroup_card_prime_mul_prime_of_card_two_pow_mul_prime_mul_prime
    {u : ℕ} (hpq : p ≠ q) (hq2 : q ≠ 2) (hNoMixed : ∀ j : ℕ, (p * 2 ^ j) % q ≠ 1)
    (hG : Nat.card G = 2 ^ u * (p * q)) :
    ∃ H : Subgroup G, Nat.card H = p * q := by
  let P : Sylow q G := Classical.choice inferInstance
  obtain ⟨H, hH, _, _⟩ :=
    exists_subgroup_card_prime_mul_prime_le_normalizer_of_card_two_pow_mul_prime_mul_prime
      hpq hq2 hNoMixed P hG
  exact ⟨H, hH⟩

/-- Every group of order `2^u * 35` has a subgroup of order thirty-five. -/
theorem exists_subgroup_card_thirty_five_of_card_two_pow_mul_thirty_five
    {u : ℕ} (hG : Nat.card G = 2 ^ u * 35) : ∃ H : Subgroup G, Nat.card H = 35 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact exists_subgroup_card_prime_mul_prime_of_card_two_pow_mul_prime_mul_prime
    (p := 5) (q := 7) (by decide) (by decide)
    (mul_two_pow_mod_ne_one_of_pow (m := 3) (by decide) (by decide) (by decide)) hG

/-- Every group of order `2^u * 51` has a subgroup of order fifty-one. -/
theorem exists_subgroup_card_fifty_one_of_card_two_pow_mul_fifty_one
    {u : ℕ} (hG : Nat.card G = 2 ^ u * 51) : ∃ H : Subgroup G, Nat.card H = 51 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact exists_subgroup_card_prime_mul_prime_of_card_two_pow_mul_prime_mul_prime
    (p := 3) (q := 17) (by decide) (by decide)
    (mul_two_pow_mod_ne_one_of_pow (m := 8) (by decide) (by decide) (by decide)) hG

end Erdos1160

/-- info: 'Erdos1160.mul_two_pow_mod_ne_one_of_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_two_pow_mod_ne_one_of_pow

/-- info: 'Erdos1160.card_sylow_eq_two_pow_of_card_two_pow_mul_prime_mul_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_eq_two_pow_of_card_two_pow_mul_prime_mul_prime

/-- info: 'Erdos1160.exists_card_normalizer_sylow_of_card_two_pow_mul_prime_mul_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_card_normalizer_sylow_of_card_two_pow_mul_prime_mul_prime

/-- info: 'Erdos1160.exists_subgroup_card_prime_mul_prime_le_normalizer_of_card_two_pow_mul_prime_mul_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_subgroup_card_prime_mul_prime_le_normalizer_of_card_two_pow_mul_prime_mul_prime

/-- info: 'Erdos1160.exists_subgroup_card_prime_mul_prime_of_card_two_pow_mul_prime_mul_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_subgroup_card_prime_mul_prime_of_card_two_pow_mul_prime_mul_prime

/-- info: 'Erdos1160.exists_subgroup_card_thirty_five_of_card_two_pow_mul_thirty_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_subgroup_card_thirty_five_of_card_two_pow_mul_thirty_five

/-- info: 'Erdos1160.exists_subgroup_card_fifty_one_of_card_two_pow_mul_fifty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_subgroup_card_fifty_one_of_card_two_pow_mul_fifty_one

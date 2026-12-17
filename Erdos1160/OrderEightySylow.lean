module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.PrimeSylowElements

/-!
# Normal Sylow subgroups at order eighty

If there are sixteen Sylow five subgroups, their sixty-four nonidentity
elements leave precisely enough elements for one Sylow two subgroup.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- When the Sylow `p` count must be one or the full cofactor, one of the
two Sylow subgroups of a group of order `2^a * p` is normal. -/
theorem order_two_pow_mul_prime_has_normal_sylow {p a : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hcases : ∀ n : ℕ, n ∣ 2 ^ a → n ≡ 1 [MOD p] → n = 1 ∨ n = 2 ^ a)
    (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ a * p) :
    HasNormalPrime p G ∨ HasNormalSylowTwo G := by
  let Q : Sylow p G := Classical.choice inferInstance
  have hcard (R : Sylow p G) : Nat.card R = p ∧ R.index = 2 ^ a :=
    sylow_card_index_of_card_eq_two_pow_mul_prime R hp2 hG
  rcases hcases _ ((hcard Q).2 ▸ Q.card_dvd_index) (card_sylow_modEq_one p G) with h | h
  · let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨Q, Q.normal_of_subsingleton, (hcard Q).1⟩
  · have hp : p.Prime := Fact.out
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let S : Set G := {g | orderOf g ≠ p}
    have hS : S.ncard ≤ 2 ^ a := by
      have hcount := sylow_card_mul_pred_le_card_orderOf (fun R => (hcard R).1)
      rw [h] at hcount
      have hadd := Set.ncard_add_ncard_compl ({g : G | orderOf g = p} : Set G)
      change Nat.card {g : G // orderOf g = p} + S.ncard = Nat.card G at hadd
      have hprod : 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * p := by
        rw [← Nat.mul_succ]
        change 2 ^ a * (p - 1 + 1) = 2 ^ a * p
        rw [Nat.sub_add_cancel hp.one_lt.le]
      omega
    have hnd : ¬ 2 ∣ p := fun hd =>
      hp2 (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm
    have hnot : ¬ p ∣ 2 ^ a := fun hd =>
      hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
    have heq (P : Sylow 2 G) : ((P : Subgroup G) : Set G) = S := by
      have hP : Nat.card P = 2 ^ a :=
        (sylow_card_index_of_card_eq_prime_pow_mul P hG hnd).1
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ S.toFinite
      · intro x hx he
        have hd := (P : Subgroup G).orderOf_dvd_natCard hx
        rw [he, hP] at hd
        exact hnot hd
      · have hc : ((P : Subgroup G) : Set G).ncard = 2 ^ a := hP
        exact hc ▸ hS
    let : Subsingleton (Sylow 2 G) :=
      ⟨fun P P' => Sylow.ext (SetLike.coe_injective ((heq P).trans (heq P').symm))⟩
    let P : Sylow 2 G := Classical.choice inferInstance
    exact Or.inr ⟨P, P.normal_of_subsingleton⟩

/-- At order eighty there is a normal Sylow subgroup of order five or sixteen. -/
theorem order_eighty_has_normal_sylow (G : FiniteGrp.{0}) (hG : Nat.card G = 80) :
    HasNormalPrime 5 G ∨ HasNormalSylowTwo G := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine order_two_pow_mul_prime_has_normal_sylow (a := 4) (by decide) ?_ G hG
  intro n hd hm
  have hle : n ≤ 16 := Nat.le_of_dvd (by decide) hd
  change n % 5 = 1 at hm
  have hc : n = 1 ∨ n = 6 ∨ n = 11 ∨ n = 16 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact ((by decide : ¬ 6 ∣ 16) hd).elim
  · exact ((by decide : ¬ 11 ∣ 16) hd).elim
  · exact Or.inr rfl

/-- info: 'Erdos1160.order_eighty_has_normal_sylow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_eighty_has_normal_sylow

end Erdos1160

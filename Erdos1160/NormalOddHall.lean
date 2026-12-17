module

public import Erdos1160.NormalOddCentralizer
public import Erdos1160.OrderFifteenCyclic
public import Erdos1160.SelfCentralizingOddHall

/-!
# Normal odd Hall subgroups at odd part nine or fifteen
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G]

private theorem isMulCommutative_of_card_one (hG : Nat.card G = 1) : IsMulCommutative G := by
  let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG).1
  exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩

variable [Finite G]

private theorem isMulCommutative_of_card_dvd_nine_or_fifteen {q : ℕ}
    (hq : q = 9 ∨ q = 15) (hG : Nat.card G ∣ q) : IsMulCommutative G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rcases hq with rfl | rfl
  · obtain ⟨i, hi, hG'⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (show Nat.card G ∣ 3 ^ 2 from hG)
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl
    · exact isMulCommutative_of_card_one hG'
    · let : IsCyclic G := isCyclic_of_prime_card (p := 3) hG'
      infer_instance
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hG'
  · obtain ⟨d, e, hd, he, hG'⟩ := exists_dvd_and_dvd_of_dvd_mul
      (show Nat.card G ∣ 3 * 5 from hG)
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with rfl | rfl <;>
      rcases (Nat.dvd_prime Nat.prime_five).mp he with rfl | rfl
    · exact isMulCommutative_of_card_one hG'
    · let : IsCyclic G := isCyclic_of_prime_card (p := 5) hG'
      infer_instance
    · let : IsCyclic G := isCyclic_of_prime_card (p := 3) hG'
      infer_instance
    · exact isMulCommutative_of_card_fifteen hG'

/-- A solvable group with odd part nine or fifteen and trivial normal 2-core
has a self-centralizing normal abelian Hall subgroup of odd order. -/
theorem exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen
    [Group.IsSolvable G] {a q : ℕ} (hq : q = 9 ∨ q = 15) (hG : Nat.card G = 2 ^ a * q)
    (hcore : ∀ N : Subgroup G, N.Normal → IsPGroup 2 N → N = ⊥) :
    ∃ H : Subgroup G, H.Normal ∧ Nat.card H = q ∧ IsMulCommutative H ∧
      Subgroup.centralizer (H : Set G) = H := by
  have hcomm (N : Subgroup G) (_ : N.Normal) (hodd : Odd (Nat.card N)) : IsMulCommutative N := by
    have hcop : (Nat.card N).Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).symm
    exact isMulCommutative_of_card_dvd_nine_or_fifteen hq
      ((hcop.pow_right a).dvd_of_dvd_mul_left (hG ▸ N.card_subgroup_dvd_card))
  obtain ⟨H, hH, hodd, hcentral⟩ := exists_normal_odd_selfCentralizing_of_solvable hcore hcomm
  let : H.Normal := hH
  exact ⟨H, hH, card_eq_oddCofactor_of_selfCentralizing H hq hG hodd hcentral,
    hcomm H hH hodd, hcentral⟩

end Erdos1160

/-- info: 'Erdos1160.exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen

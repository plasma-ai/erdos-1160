module

public import Erdos1160.OrderOneTwentyNormalFive
public import Erdos1160.OrderSixtySimpleOrNormalFive
public import Erdos1160.PrimeCofactor
public import Erdos1160.SolvableNormalElementary
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Solvable groups of order 120

A normal elementary abelian subgroup has one of five small orders.
If it is not the Sylow five subgroup, a normal Sylow five subgroup
in the quotient lifts to a subgroup with characteristic Sylow five subgroup.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem exists_normal_five_of_card_forty {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 40) : ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 := by
  apply exists_normal_prime_of_unique_sylow_count Nat.prime_five (m := 8) (by decide) _ hG
  intro d hd hm
  have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
  change d % 5 = 1 % 5 at hm
  have h : d = 1 ∨ d = 6 := by omega
  rcases h with rfl | rfl
  · rfl
  · exact ((by decide : ¬ 6 ∣ 8) hd).elim

private theorem exists_normal_five_of_solvable_card_sixty {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : Nat.card G = 60) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 := by
  classical
  by_contra hn
  let : IsSimpleGroup G := isSimpleGroup_of_no_normal_five_of_card_sixty hG hn
  obtain ⟨A, hA, hne, hcomm⟩ := exists_nontrivial_normal_abelian (G := G)
  let : A.Normal := hA
  have ht : A = ⊤ := (Subgroup.Normal.eq_bot_or_eq_top A).resolve_left hne
  have hmem (x : G) : x ∈ A := ht ▸ Subgroup.mem_top x
  have hmul (x y : G) : x * y = y * x :=
    congrArg Subtype.val (hcomm.is_comm.comm (⟨x, hmem x⟩ : A) ⟨y, hmem y⟩)
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := hmul }
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hP : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 12) hG (by decide)).1
  exact hn ⟨P, inferInstance, hP⟩

private theorem elementary_order_cases {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (hdvd : p ^ r ∣ 120) :
    p ^ r = 2 ∨ p ^ r = 3 ∨ p ^ r = 4 ∨ p ^ r = 5 ∨ p ^ r = 8 := by
  have hd : p ∣ 2 ^ 3 * (3 * 5) := (dvd_pow_self p hr.ne').trans hdvd
  rcases hp.dvd_mul.mp hd with h2 | h15
  · have he := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one
    subst p
    have hlt : r < 4 := lt_of_not_ge fun h =>
      (by decide : ¬ 2 ^ 4 ∣ 120) ((pow_dvd_pow 2 h).trans hdvd)
    interval_cases r <;> decide
  · rcases hp.dvd_mul.mp h15 with h3 | h5
    · have he := ((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hp.ne_one
      subst p
      have hlt : r < 2 := lt_of_not_ge fun h =>
        (by decide : ¬ 3 ^ 2 ∣ 120) ((pow_dvd_pow 3 h).trans hdvd)
      have hr1 : r = 1 := by omega
      rw [hr1]
      decide
    · have he := ((Nat.dvd_prime Nat.prime_five).mp h5).resolve_left hp.ne_one
      subst p
      have hlt : r < 2 := lt_of_not_ge fun h =>
        (by decide : ¬ 5 ^ 2 ∣ 120) ((pow_dvd_pow 5 h).trans hdvd)
      have hr1 : r = 1 := by omega
      rw [hr1]
      decide

private theorem normal_five_of_small_normal_subgroup {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : Nat.card G = 120) (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 2 ∨ Nat.card N = 3 ∨ Nat.card N = 4 ∨ Nat.card N = 8) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 := by
  have hquot : Nat.card (G ⧸ N) = 60 ∨ Nat.card (G ⧸ N) = 40 ∨
      Nat.card (G ⧸ N) = 30 ∨ Nat.card (G ⧸ N) = 15 := by
    rw [← N.index_eq_card, N.index_eq_card_div, hG]
    rcases hN with h | h | h | h <;> rw [h] <;> decide
  have hnormal : ∃ T : Subgroup (G ⧸ N), T.Normal ∧ Nat.card T = 5 := by
    rcases hquot with h | h | h | h
    · exact exists_normal_five_of_solvable_card_sixty h
    · exact exists_normal_five_of_card_forty h
    · exact exists_normal_five_of_card_thirty h
    · exact exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 3) (by decide) (by decide) h
  obtain ⟨T, hTnormal, hT⟩ := hnormal
  let K := T.comap (QuotientGroup.mk' N)
  let : K.Normal := hTnormal.comap _
  have hidx : K.index = Nat.card (G ⧸ N) / 5 := by
    rw [T.index_comap_of_surjective (QuotientGroup.mk'_surjective N), T.index_eq_card_div, hT]
  have hK := K.card_mul_index
  rw [hidx, hG] at hK
  have hKcard : Nat.card K = 10 ∨ Nat.card K = 15 ∨ Nat.card K = 20 ∨ Nat.card K = 40 := by
    rcases hquot with h | h | h | h <;> rw [h] at hK <;> omega
  have hKnormal : ∃ P : Subgroup K, P.Normal ∧ Nat.card P = 5 := by
    rcases hKcard with h | h | h | h
    · exact exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 2) (by decide) (by decide) h
    · exact exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 3) (by decide) (by decide) h
    · exact exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 4) (by decide) (by decide) h
    · exact exists_normal_five_of_card_forty h
  obtain ⟨P, hPnormal, hP⟩ := hKnormal
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let S : Sylow 5 K := Sylow.ofCard P (by
    rw [hP]
    rcases hKcard with h | h | h | h <;> rw [h] <;> decide +kernel)
  let : P.Characteristic := S.characteristic_of_normal hPnormal
  refine ⟨P.map K.subtype, inferInstance, ?_⟩
  exact (Nat.card_congr (P.equivMapOfInjective K.subtype Subtype.val_injective).toEquiv).symm.trans hP

/-- A solvable group of order 120 has a normal subgroup of order five. -/
theorem exists_normal_five_of_solvable_card_one_twenty {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : Nat.card G = 120) : ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  obtain ⟨N, p, r, hN, hp, hr, ⟨e⟩⟩ := exists_normal_elementary_abelian (G := G)
  let : N.Normal := hN
  let : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card N = p ^ r := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hdvd : p ^ r ∣ 120 := by rw [← hcard, ← hG]; exact N.card_subgroup_dvd_card
  rcases elementary_order_cases hp hr hdvd with h | h | h | h | h
  · exact normal_five_of_small_normal_subgroup hG N (Or.inl (hcard.trans h))
  · exact normal_five_of_small_normal_subgroup hG N (Or.inr (Or.inl (hcard.trans h)))
  · exact normal_five_of_small_normal_subgroup hG N (Or.inr (Or.inr (Or.inl (hcard.trans h))))
  · exact ⟨N, hN, hcard.trans h⟩
  · exact normal_five_of_small_normal_subgroup hG N (Or.inr (Or.inr (Or.inr (hcard.trans h))))

/-- At most 264 group classes of order 120 are solvable. -/
theorem solvable_one_twenty_classes_le : gWith (fun G => Group.IsSolvable G) 120 ≤ 264 := by
  have h : classesWith (fun G => Group.IsSolvable G) 120 ⊆ classesWith (HasNormalPrime 5) 120 := by
    rintro _ ⟨G, ⟨hG, hsolv⟩, rfl⟩
    exact ⟨G, ⟨hG, exists_normal_five_of_solvable_card_one_twenty hG⟩, rfl⟩
  exact (Set.ncard_le_ncard h (classesWith_finite (HasNormalPrime 5) 120)).trans
    normal_five_one_twenty_classes_le

end Erdos1160

/-- info: 'Erdos1160.solvable_one_twenty_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvable_one_twenty_classes_le

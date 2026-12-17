module

public import Erdos1160.SmallValues
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.Sylow

/-!
# Small group counts from Sylow theory

A group of prime-square order is cyclic or the direct product of two cyclic
groups of prime order. Both Sylow subgroups of an order-fifteen group are normal,
so their generators commute and give a generator of the whole group.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- There are exactly two group classes at each prime-square order. -/
theorem g_prime_sq {p : ℕ} (hp : p.Prime) : g (p ^ 2) = 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : Finite (Multiplicative (ZMod (p ^ 2))) := inferInstanceAs (Finite (ZMod (p ^ 2)))
  let : Finite (Multiplicative (ZMod p × ZMod p)) := inferInstanceAs (Finite (ZMod p × ZMod p))
  let A := FiniteGrp.of (Multiplicative (ZMod (p ^ 2)))
  let B := FiniteGrp.of (Multiplicative (ZMod p × ZMod p))
  have hA : Nat.card A = p ^ 2 := by
    change Nat.card (Multiplicative (ZMod (p ^ 2))) = p ^ 2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB : Nat.card B = p ^ 2 := by
    change Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, pow_two]
  let : IsCyclic A := inferInstanceAs (IsCyclic (Multiplicative (ZMod (p ^ 2))))
  have hne : cls A ≠ cls B := by
    intro h
    obtain ⟨e⟩ := (cls_eq_iff A B).mp h
    have hexp : Monoid.exponent B = p := by
      change AddMonoid.exponent (ZMod p × ZMod p) = p
      simp [AddMonoid.exponent_prod]
    exact ((not_isCyclic_iff_exponent_eq_prime hp hB).mpr hexp) (e.isCyclic.mp inferInstance)
  have hclassify (G : FiniteGrp.{0}) (hG : Nat.card G = p ^ 2) :
      cls G = cls A ∨ cls G = cls B := by
    by_cases hcyc : IsCyclic G
    · exact Or.inl ((cls_eq_iff G A).mpr ⟨mulEquivOfCyclicCardEq (hG.trans hA.symm)⟩)
    · have hexp := (not_isCyclic_iff_exponent_eq_prime hp hG).mp hcyc
      have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq hG
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p (by rw [hG, pow_two]; exact dvd_mul_right p p)
      let P := Subgroup.zpowers x
      have hP : Nat.card P = p := (Nat.card_zpowers x).trans hx
      obtain ⟨y, hy⟩ : ∃ y : G, y ∉ P := by
        by_contra! hall
        have ht : P = ⊤ := eq_top_iff.mpr fun g _ => hall g
        rw [ht, Subgroup.card_top, hG] at hP
        have hlt : p < p ^ 2 := by
          simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < 2 by decide)
        exact hlt.ne' hP
      have hy1 : y ≠ 1 := fun he => hy (he ▸ P.one_mem)
      let Q := Subgroup.zpowers y
      have hQ : Nat.card Q = p := (Nat.card_zpowers y).trans
        (orderOf_eq_prime (hexp ▸ Monoid.pow_exponent_eq_one y) hy1)
      have hd : Disjoint P Q := by
        rw [disjoint_iff]
        have hdiv : Nat.card (P ⊓ Q : Subgroup G) ∣ p :=
          hP ▸ Subgroup.card_dvd_of_le inf_le_left
        rcases (Nat.dvd_prime hp).mp hdiv with h | h
        · exact (P ⊓ Q).eq_bot_of_card_eq h
        · have hh : P ⊓ Q = Q := Subgroup.eq_of_le_of_card_ge inf_le_right (hQ.trans h.symm).le
          have hle : Q ≤ P := hh ▸ inf_le_left
          exact (hy (hle (Subgroup.mem_zpowers y))).elim
      have hcomp := Subgroup.isComplement'_of_card_mul_and_disjoint
        (by rw [hP, hQ, hG, pow_two]) hd
      let f := P.subtype.noncommCoprod Q.subtype fun x y => hcomm.is_comm.comm x y
      let e := MulEquiv.ofBijective f ((Subgroup.isComplement_iff_bijective P Q).mp hcomp)
      have hC : Nat.card (Multiplicative (ZMod p)) = p := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      exact Or.inr ((cls_eq_iff G B).mpr
        ⟨e.symm.trans ((mulEquivOfPrimeCardEq hP hC).prodCongr (mulEquivOfPrimeCardEq hQ hC))⟩)
  have hmodels : cls '' {G : FiniteGrp.{0} | Nat.card G = p ^ 2} = {cls A, cls B} := by
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact hclassify G hG
    · rintro (rfl | rfl)
      · exact ⟨A, hA, rfl⟩
      · exact ⟨B, hB, rfl⟩
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = p ^ 2}).ncard = 2
  rw [hmodels, Set.ncard_pair hne]

/-- There are exactly two groups of order nine up to isomorphism. -/
theorem g_nine : g 9 = 2 := g_prime_sq (p := 3) Nat.prime_three

/-- There is exactly one group of order fifteen up to isomorphism. -/
theorem g_fifteen : g 15 = 1 := by
  let A := FiniteGrp.of (Multiplicative (ZMod 15))
  have hA : Nat.card A = 15 := by
    change Nat.card (Multiplicative (ZMod 15)) = 15
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : IsCyclic A := inferInstanceAs (IsCyclic (Multiplicative (ZMod 15)))
  refine g_eq_one_of_forall A hA fun G hG => ?_
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 3 G := Classical.choice Sylow.nonempty
  let Q : Sylow 5 G := Classical.choice Sylow.nonempty
  have hP : Nat.card P = 3 := by
    rw [P.card_eq_multiplicity, hG]
    decide +kernel
  have hQ : Nat.card Q = 5 := by
    rw [Q.card_eq_multiplicity, hG]
    decide +kernel
  have hPi : (P : Subgroup G).index = 5 := by
    have h := (P : Subgroup G).card_mul_index
    rw [hP, hG] at h
    omega
  have hQi : (Q : Subgroup G).index = 3 := by
    have h := (Q : Subgroup G).card_mul_index
    rw [hQ, hG] at h
    omega
  have hPN : (P : Subgroup G).Normal := by
    have hd := P.card_dvd_index
    rw [hPi] at hd
    have hc : Nat.card (Sylow 3 G) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_five).mp hd with h | h
      · exact h
      · have hm := card_sylow_modEq_one 3 G
        rw [h] at hm
        exact ((by decide : ¬ (5 ≡ 1 [MOD 3])) hm).elim
    let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact P.normal_of_subsingleton
  have hQN : (Q : Subgroup G).Normal := by
    have hd := Q.card_dvd_index
    rw [hQi] at hd
    have hc : Nat.card (Sylow 5 G) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
      · exact h
      · have hm := card_sylow_modEq_one 5 G
        rw [h] at hm
        exact ((by decide : ¬ (3 ≡ 1 [MOD 5])) hm).elim
    let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Q.normal_of_subsingleton
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 3 (by rw [hP])
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Q) 5 (by rw [hQ])
  have hd : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
    Subgroup.disjoint_of_coprime_natCard (by rw [hP, hQ]; decide)
  have hc : Commute (x : G) (y : G) :=
    Subgroup.commute_of_normal_of_disjoint (P : Subgroup G) (Q : Subgroup G)
      hPN hQN hd (x : G) (y : G) x.property y.property
  have hx' : orderOf (x : G) = 3 := (Subgroup.orderOf_coe x).trans hx
  have hy' : orderOf (y : G) = 5 := (Subgroup.orderOf_coe y).trans hy
  have hxy : orderOf ((x : G) * (y : G)) = Nat.card G := by
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx', hy']; decide), hx', hy', hG]
  let : IsCyclic G := isCyclic_of_orderOf_eq_card _ hxy
  exact ⟨mulEquivOfCyclicCardEq (hG.trans hA.symm)⟩

end Erdos1160

/-- info: 'Erdos1160.g_prime_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_prime_sq

/-- info: 'Erdos1160.g_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_fifteen

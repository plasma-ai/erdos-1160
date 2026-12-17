module

public import Erdos1160.PrimeSquareAndFifteen
public import Erdos1160.PrimeSylowElements
public import Erdos1160.PrimeTimesSmaller
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Groups of order one hundred five

If there are fifteen Sylow seven subgroups, counting prime-order elements
forces the Sylow five subgroup to be normal. A normal subgroup of order
seven in the quotient lifts to a normal subgroup of order thirty-five.
Its unique Sylow seven subgroup is characteristic and hence normal in the
original group.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem normal_seven_of_normal_five {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 105) (N : Subgroup G) [N.Normal] (hN : Nat.card N = 5) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 7 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hquot : Nat.card (G ⧸ N) = 7 * 3 := by
    rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
  obtain ⟨T, hTnormal, hT⟩ := exists_normal_prime_of_card_mul_of_lt Nat.prime_seven
    (by decide : 0 < 3) (by decide) hquot
  let K := T.comap (QuotientGroup.mk' N)
  let : K.Normal := hTnormal.comap _
  have hidx : K.index = 3 := by
    rw [T.index_comap_of_surjective (QuotientGroup.mk'_surjective N), T.index_eq_card_div, hquot, hT]
  have hK : Nat.card K = 7 * 5 := by
    have h := K.card_mul_index
    rw [hidx, hG] at h
    omega
  obtain ⟨P, hPnormal, hP⟩ := exists_normal_prime_of_card_mul_of_lt Nat.prime_seven
    (by decide : 0 < 5) (by decide) hK
  let S : Sylow 7 K := Sylow.ofCard P (by rw [hP, hK]; decide +kernel)
  let : P.Characteristic := S.characteristic_of_normal hPnormal
  refine ⟨P.map K.subtype, inferInstance, ?_⟩
  exact (Nat.card_congr (P.equivMapOfInjective K.subtype Subtype.val_injective).toEquiv).symm.trans hP

/-- Every group of order one hundred five has a normal subgroup of order seven. -/
theorem exists_normal_seven_of_card_one_hundred_five {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 105) : ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 7 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := Classical.choice inferInstance
  have hP (R : Sylow 7 G) : Nat.card R = 7 ∧ R.index = 15 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 15) hG (by decide)
  have h7le : Nat.card (Sylow 7 G) ≤ 15 := Nat.le_of_dvd (by decide)
    ((hP P).2 ▸ P.card_dvd_index)
  have h7mod := card_sylow_modEq_one (p := 7) (G := G)
  change Nat.card (Sylow 7 G) % 7 = 1 % 7 at h7mod
  have h7cases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 ∨ Nat.card (Sylow 7 G) = 15 :=
    by omega
  rcases h7cases with h7 | h7 | h7
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h7.le
    exact ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  · have hdvd : 8 ∣ 15 := h7 ▸ (hP P).2 ▸ P.card_dvd_index
    exact (by decide : ¬ 8 ∣ 15) hdvd |>.elim
  · let Q : Sylow 5 G := Classical.choice inferInstance
    have hQ (R : Sylow 5 G) : Nat.card R = 5 ∧ R.index = 21 := by
      simpa only [pow_one] using
        sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 21) hG (by decide)
    have hseven := sylow_card_mul_pred_le_card_orderOf (fun R => (hP R).1)
    have hfive := sylow_card_mul_pred_le_card_orderOf (fun R => (hQ R).1)
    have hadd := Set.ncard_add_ncard_compl ({x : G | orderOf x = 7} : Set G)
    change Nat.card {x : G // orderOf x = 7} + Nat.card {x : G // orderOf x ≠ 7} = Nat.card G at hadd
    let f (x : {g : G // orderOf g = 5}) : {g : G // orderOf g ≠ 7} :=
      ⟨x, by rw [x.property]; decide⟩
    have hinj : Function.Injective f := by
      intro x y h
      exact Subtype.ext (congrArg (fun z : {g : G // orderOf g ≠ 7} => (z : G)) h)
    have hle := Nat.card_le_card_of_injective f hinj
    have h5mod := card_sylow_modEq_one (p := 5) (G := G)
    change Nat.card (Sylow 5 G) % 5 = 1 % 5 at h5mod
    have h5 : Nat.card (Sylow 5 G) = 1 := by
      rw [h7] at hseven
      omega
    let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h5.le
    let : (Q : Subgroup G).Normal := Q.normal_of_subsingleton
    exact normal_seven_of_normal_five hG Q (hQ Q).1

/-- Counting the normal Sylow seven extensions bounds the classes of order one hundred five. -/
theorem g_one_hundred_five_le_fifteen : g 105 ≤ 15 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 105} =
      {G : FiniteGrp.{0} | Nat.card G = 105 ∧ HasNormalPrime 7 G} := by
    ext G
    exact ⟨fun h => ⟨h, exists_normal_seven_of_card_one_hundred_five h⟩, And.left⟩
  calc
    g 105 = gWith (HasNormalPrime 7) 105 := by
      unfold g gWith
      rw [horders]
    _ ≤ 15 * g 15 := normal_prime_classes_le 7 15 (by decide)
    _ = 15 := by rw [g_fifteen, mul_one]

/-- info: 'Erdos1160.g_one_hundred_five_le_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_five_le_fifteen

end Erdos1160

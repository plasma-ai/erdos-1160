module

public import Erdos1160.PrimeSylowElements
public import Erdos1160.PrimeTimesSmaller
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Groups of order thirty

If there are six Sylow five subgroups, the count of elements of order five
forces the Sylow three subgroup to be normal. A normal subgroup of order
five in the quotient then lifts to a normal subgroup of order fifteen.
Its unique Sylow five subgroup is characteristic, hence normal in the
original group.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem normal_five_of_normal_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 30) (N : Subgroup G) [N.Normal] (hN : Nat.card N = 3) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hquot : Nat.card (G ⧸ N) = 5 * 2 := by
    rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
  obtain ⟨T, hTnormal, hT⟩ := exists_normal_prime_of_card_mul_of_lt Nat.prime_five
    (by decide : 0 < 2) (by decide) hquot
  let K := T.comap (QuotientGroup.mk' N)
  let : K.Normal := hTnormal.comap _
  have hidx : K.index = 2 := by
    rw [T.index_comap_of_surjective (QuotientGroup.mk'_surjective N), T.index_eq_card_div, hquot, hT]
  have hK : Nat.card K = 5 * 3 := by
    have h := K.card_mul_index
    rw [hidx, hG] at h
    omega
  obtain ⟨P, hPnormal, hP⟩ := exists_normal_prime_of_card_mul_of_lt Nat.prime_five
    (by decide : 0 < 3) (by decide) hK
  let S : Sylow 5 K := Sylow.ofCard P (by rw [hP, hK]; decide +kernel)
  let : P.Characteristic := S.characteristic_of_normal hPnormal
  refine ⟨P.map K.subtype, inferInstance, ?_⟩
  exact (Nat.card_congr (P.equivMapOfInjective K.subtype Subtype.val_injective).toEquiv).symm.trans hP

/-- Every group of order thirty has a normal subgroup of order five. -/
theorem exists_normal_five_of_card_thirty {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 30) : ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := Classical.choice inferInstance
  have hP (R : Sylow 5 G) : Nat.card R = 5 ∧ R.index = 6 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 6) hG (by decide)
  have h5le : Nat.card (Sylow 5 G) ≤ 6 := Nat.le_of_dvd (by decide)
    ((hP P).2 ▸ P.card_dvd_index)
  have h5mod := card_sylow_modEq_one (p := 5) (G := G)
  change Nat.card (Sylow 5 G) % 5 = 1 % 5 at h5mod
  have h5cases : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 := by omega
  rcases h5cases with h5 | h5
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h5.le
    exact ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  · let Q : Sylow 3 G := Classical.choice inferInstance
    have hQ (R : Sylow 3 G) : Nat.card R = 3 ∧ R.index = 10 := by
      simpa only [pow_one] using
        sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 10) hG (by decide)
    have hfive := sylow_card_mul_pred_le_card_orderOf (fun R => (hP R).1)
    have hthree := sylow_card_mul_pred_le_card_orderOf (fun R => (hQ R).1)
    have hadd := Set.ncard_add_ncard_compl ({x : G | orderOf x = 5} : Set G)
    change Nat.card {x : G // orderOf x = 5} + Nat.card {x : G // orderOf x ≠ 5} = Nat.card G at hadd
    let f (x : {g : G // orderOf g = 3}) : {g : G // orderOf g ≠ 5} :=
      ⟨x, by rw [x.property]; decide⟩
    have hinj : Function.Injective f := by
      intro x y h
      exact Subtype.ext (congrArg (fun z : {g : G // orderOf g ≠ 5} => (z : G)) h)
    have hle := Nat.card_le_card_of_injective f hinj
    have h3mod := card_sylow_modEq_one (p := 3) (G := G)
    change Nat.card (Sylow 3 G) % 3 = 1 % 3 at h3mod
    have h3 : Nat.card (Sylow 3 G) = 1 := by
      rw [h5] at hfive
      omega
    let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp h3.le
    let : (Q : Subgroup G).Normal := Q.normal_of_subsingleton
    exact normal_five_of_normal_three hG Q (hQ Q).1

/-- Counting the normal Sylow five extensions bounds the classes of order thirty. -/
theorem g_thirty_le : g 30 ≤ 12 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 30} =
      {G : FiniteGrp.{0} | Nat.card G = 30 ∧ HasNormalPrime 5 G} := by
    ext G
    exact ⟨fun h => ⟨h, exists_normal_five_of_card_thirty h⟩, And.left⟩
  calc
    g 30 = gWith (HasNormalPrime 5) 30 := by
      unfold g gWith
      rw [horders]
    _ ≤ 6 * g 6 := normal_prime_classes_le 5 6 (by decide)
    _ = 12 := by rw [show g 6 = 2 from g_twice_prime Nat.prime_three (by decide)]

/-- info: 'Erdos1160.g_thirty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_thirty_le

end Erdos1160

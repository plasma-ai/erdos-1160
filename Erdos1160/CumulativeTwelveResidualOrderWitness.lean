module

public import Erdos1160.Classes
public import Erdos1160.CumulativeTwelveRemainingSolvableSubtotal
public import Erdos1160.JointFiniteSeedAfterTwiceSixtyPrimeOrders

import all Erdos1160.CumulativeElevenUpperHalfRegular
import all Erdos1160.CumulativeTwelveRemainingSolvableSubtotal
import all Erdos1160.JointFiniteSeedAfter3500
import all Erdos1160.JointFiniteSeedAfter3968
import all Erdos1160.JointFiniteSeedAfterTwelveCountBatches
import all Erdos1160.CumulativeTwelveExpandedPrime
import all Erdos1160.CumulativeTwelveNonpowers
import all Erdos1160.JointFiniteSeed
import all Erdos1160.JointFiniteSeedAfter3456
import all Erdos1160.JointFiniteSeedAfter3840
import all Erdos1160.JointFiniteSeedAfter3840And2304
import all Erdos1160.JointFiniteSeedAfterSmallSylowImageOrders
import all Erdos1160.JointFiniteSeedAfterSimpleDivisorOrders
import all Erdos1160.JointFiniteSeedAfterSolvableOrders
import all Erdos1160.JointFiniteSeedAfterSylowKernelOrders
import all Erdos1160.JointFiniteSeedAfterTransferOrders
import all Erdos1160.JointFiniteSeedAfterTwiceOdd
import all Erdos1160.JointFiniteSeedAfterTwiceSixtyPrimeOrders

/-!
# Coverage witnesses for the twelfth upper half

Each checked witness identifies either a listed order, an order already
covered by an earlier count, or a prime with a regular Sylow certificate.
-/

public section

open Finset

namespace Erdos1160

/-- A selected order, an earlier count, or a regular Sylow certificate. -/
inductive TwelveOrderWitnessCode where
  | prime (p : ℕ)
  | expanded (i : ℕ)
  | listed
  | beforeUpper
  | order2304
  | order3072
  | order3456
  | order3840
  | order3584
  | fullIndex
  | normalPrimePower
  | twiceOdd
  | counted
  | further
  | solvable
  | transfer
  | simpleDivisor
  | sylowKernel
  | smallSylowImage
  | twiceSixtyPrime

private def TwelvePrimeWitness (n p : ℕ) : Prop :=
  SylowPrimeCertificate n p ∧ (n / p ≤ 128 ∨ n / p ∈ largerCofactors)

private theorem upperPrime_isSome_of_witness {n p : ℕ} (h : TwelvePrimeWitness n p) :
    (upperPrime n).isNone = false := by
  obtain ⟨hcert, hallowed⟩ := h
  have hp : p.Prime := hcert.2.1
  have hn : n ≠ 0 := ne_of_gt (by
    rw [hcert.1]
    exact Nat.mul_pos hp.pos hcert.2.2.1)
  have hdvd : p ∣ n := ⟨n / p, hcert.1⟩
  have hsome : (upperPrime n).isSome := by
    unfold upperPrime chooseSylowPrime
    refine List.find?_isSome.mpr ⟨p, ?_, ?_⟩
    · exact List.mem_reverse.mpr ((Nat.mem_primeFactorsList hn).mpr ⟨hp, hdvd⟩)
    · simp [hcert, hallowed]
  cases hsearch : upperPrime n <;> simp_all

private def ExpandedPrimeWitness (n i : ℕ) : Prop :=
  if hi : i < expandedPrimeRows.size then expandedPrimeOrder ⟨i, hi⟩ = n else False

private structure WitnessCheck where
  valid : Prop
  decidable : Decidable valid

private def witnessCheck (P : Prop) [Decidable P] : WitnessCheck := ⟨P, inferInstance⟩

private noncomputable def checkOrderWitness (n : ℕ) : TwelveOrderWitnessCode → WitnessCheck
  | .prime p => ⟨TwelvePrimeWitness n p, by
      unfold TwelvePrimeWitness
      infer_instance⟩
  | .expanded i => ⟨ExpandedPrimeWitness n i, by
      unfold ExpandedPrimeWitness
      split <;> infer_instance⟩
  | .listed => witnessCheck (n ∈ cumulativeTwelveRemainingOrderTable)
  | .beforeUpper => witnessCheck (n = 2048)
  | .order2304 => witnessCheck (n = 2304)
  | .order3072 => witnessCheck (n = 3072)
  | .order3456 => witnessCheck (n = 3456)
  | .order3840 => witnessCheck (n = 3840)
  | .order3584 => witnessCheck (n = 3584)
  | .fullIndex => witnessCheck (n ∈ cumulativeTwelveFullIndexOrders)
  | .normalPrimePower => witnessCheck (n ∈ finiteSeedTwelveNormalPrimePowerOrders)
  | .twiceOdd => witnessCheck (n ∈ cumulativeTwelveTwiceOddOrders)
  | .counted => witnessCheck (n ∈ ({2187, 2560, 3500} : Finset ℕ))
  | .further => witnessCheck (n ∈ ({2688, 3200, 3968} : Finset ℕ))
  | .solvable => witnessCheck (n ∈ cumulativeTwelveSolvableOrders)
  | .transfer => witnessCheck (n ∈ cumulativeTwelveTransferOrders)
  | .simpleDivisor => witnessCheck (n ∈ cumulativeTwelveSimpleDivisorOrders)
  | .sylowKernel => witnessCheck (n ∈ cumulativeTwelveSylowKernelOrders)
  | .smallSylowImage => witnessCheck (n ∈ cumulativeTwelveSmallSylowImageOrders)
  | .twiceSixtyPrime => witnessCheck (n ∈ cumulativeTwelveTwiceSixtyPrimeOrders)

/-- The condition checked for an order and its witness. -/
def TwelveOrderWitnessValid (n : ℕ) (code : TwelveOrderWitnessCode) : Prop :=
  (checkOrderWitness n code).valid

private noncomputable instance decTwelveOrderWitnessValid (n : ℕ) (code : TwelveOrderWitnessCode) :
    Decidable (TwelveOrderWitnessValid n code) :=
  (checkOrderWitness n code).decidable

/-- The actual residual orders lie in the exponent-twelve upper interval. -/
theorem finiteSeedTwelveAfterTwiceSixtyPrimeOrders_bounds {n : ℕ}
    (hn : n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) : 2049 ≤ n ∧ n < 4096 := by
  simp only [finiteSeedTwelveAfterTwiceSixtyPrimeOrders, finiteSeedTwelveAfterSmallSylowImageOrders,
    finiteSeedTwelveAfterSylowKernelOrders, finiteSeedTwelveAfterSimpleDivisorOrders,
    finiteSeedTwelveAfterTransferOrders, finiteSeedTwelveAfterSolvableOrders,
    finiteSeedTwelveAfter3968Orders, finiteSeedTwelveAfter3500Orders,
    finiteSeedTwelveAfterTwiceOddOrders, finiteSeedTwelveRemainingOrders,
    finiteSeedTwelveAfter3456Orders, finiteSeedTwelveAfter3840And2304Orders,
    finiteSeedTwelveAfter3840Orders, finiteSeedTwelveAfterExpandedPrimeOrders,
    finiteSeedTwelveOrders, cumulativeTwelveResidualOrders, cumulativeTwelveUpperOrders,
    mem_sdiff, mem_erase, mem_filter, mem_Ico, mem_singleton] at hn
  tauto

/-- A witness for an order still in the actual residual set puts it in the table. -/
theorem cumulativeTwelveRemainingOrderTable_mem_of_witness {n : ℕ}
    {code : TwelveOrderWitnessCode} (hn : n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders)
    (h : TwelveOrderWitnessValid n code) : n ∈ cumulativeTwelveRemainingOrderTable := by
  simp only [finiteSeedTwelveAfterTwiceSixtyPrimeOrders, finiteSeedTwelveAfterSmallSylowImageOrders,
    finiteSeedTwelveAfterSylowKernelOrders, finiteSeedTwelveAfterSimpleDivisorOrders,
    finiteSeedTwelveAfterTransferOrders, finiteSeedTwelveAfterSolvableOrders,
    finiteSeedTwelveAfter3968Orders, finiteSeedTwelveAfter3500Orders,
    finiteSeedTwelveAfterTwiceOddOrders, finiteSeedTwelveRemainingOrders,
    finiteSeedTwelveAfter3456Orders, finiteSeedTwelveAfter3840And2304Orders,
    finiteSeedTwelveAfter3840Orders, finiteSeedTwelveAfterExpandedPrimeOrders,
    finiteSeedTwelveOrders, cumulativeTwelveResidualOrders, cumulativeTwelveUpperOrders,
    mem_sdiff, mem_erase, mem_filter, mem_Ico, mem_singleton] at hn
  rcases hn with ⟨hn, hnotTwiceSixtyPrime⟩
  rcases hn with ⟨hn, hnotSmallSylowImage⟩
  rcases hn with ⟨hn, hnotSylowKernel⟩
  rcases hn with ⟨hn, hnotSimpleDivisor⟩
  rcases hn with ⟨hn, hnotTransfer⟩
  rcases hn with ⟨hn, hnotSolvable⟩
  rcases hn with ⟨hn, hnotFurther⟩
  rcases hn with ⟨hn, hnotCounted⟩
  rcases hn with ⟨hn, hnotTwiceOdd⟩
  rcases hn with ⟨hn, hnotCountedTwelve⟩
  rcases hn with ⟨hnot3456, hn⟩
  rcases hn with ⟨hnot2304, hn⟩
  rcases hn with ⟨hnot3840, hn⟩
  rcases hn with ⟨hn, hnotExpandedPrime⟩
  rcases hn with ⟨hn, hnot3072⟩
  rcases hn with ⟨⟨hlo, hhi⟩, hnotRegular⟩
  change n ∉ ({2187, 2560, 3500} : Finset ℕ) at hnotCounted
  cases code with
  | prime p => exact (hnotRegular (upperPrime_isSome_of_witness h)).elim
  | expanded i =>
    have hmem : n ∈ finiteSeedTwelveExpandedPrimeOrders := by
      change n ∈ univ.image expandedPrimeOrder
      change ExpandedPrimeWitness n i at h
      unfold ExpandedPrimeWitness at h
      split at h
      · exact mem_image.mpr ⟨_, mem_univ _, h⟩
      · contradiction
    exact (hnotExpandedPrime hmem).elim
  | listed => exact h
  | beforeUpper =>
    change n = 2048 at h
    omega
  | order2304 => exact (hnot2304 h).elim
  | order3072 => exact (hnot3072 h).elim
  | order3456 => exact (hnot3456 h).elim
  | order3840 => exact (hnot3840 h).elim
  | order3584 =>
    change n = 3584 at h
    exact (hnotCountedTwelve (mem_insert.mpr (Or.inl h))).elim
  | fullIndex =>
    exact (hnotCountedTwelve (mem_insert_of_mem (mem_union_left _ h))).elim
  | normalPrimePower =>
    exact (hnotCountedTwelve (mem_insert_of_mem (mem_union_right _ h))).elim
  | twiceOdd => exact (hnotTwiceOdd h).elim
  | counted => exact (hnotCounted h).elim
  | further => exact (hnotFurther h).elim
  | solvable => exact (hnotSolvable h).elim
  | transfer => exact (hnotTransfer h).elim
  | simpleDivisor => exact (hnotSimpleDivisor h).elim
  | sylowKernel => exact (hnotSylowKernel h).elim
  | smallSylowImage => exact (hnotSmallSylowImage h).elim
  | twiceSixtyPrime => exact (hnotTwiceSixtyPrime h).elim

end Erdos1160

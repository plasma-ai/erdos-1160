module

public import Erdos1160.OrderOneHundredTwentyEightCertificates
public import Erdos1160.OrderSixtyFourRankFourRootIsomData
public import Erdos1160.OrderSixtyFourRootIsoCheck

/-!
# Indexing the rank-four order-sixty-four isomorphism checks
-/

@[expose] public section

namespace Erdos1160

/-- Positions in the witness list whose source and representative differ. -/
def order64RankFourRootIsoNonidentityIndices : Array (Fin 137) := #[
  3, 33, 34, 36, 38, 40, 42, 44, 45, 49, 52, 53, 54, 58, 59,
  63, 64, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 83, 84,
  87, 88, 89, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106,
  107, 108, 109, 112, 115, 116, 117, 118, 119, 121, 123, 124, 125, 126, 127,
  128, 129, 130, 131, 132, 133, 134, 135, 136
]

/-- The source certificate index of a witness. -/
def order64RankFourRootIsoSource (r : Fin 137) : Fin 1060 :=
  (order64RankFourRootIsomData[r.val]!).1

/-- The representative certificate index of a witness. -/
def order64RankFourRootIsoTarget (r : Fin 137) : Fin 1060 :=
  order64RankFourRepresentativeIndices[(order64RankFourRootIsomData[r.val]!).2.1.val]!

/-- Check a numbered root isomorphism using the saved forward and inverse label maps. -/
def order64RankFourRootIsoChecked (r : Fin 137) : Prop :=
  (order128Certificate (order64RankFourRootIsoSource r)).RootIsoCheck
    (order128Certificate (order64RankFourRootIsoTarget r))
    (order64RankFourRootIsomData[r.val]!).2.2 order64RankFourRootInverseData[r.val]!

instance (r : Fin 137) : Decidable (order64RankFourRootIsoChecked r) := by
  unfold order64RankFourRootIsoChecked
  infer_instance

end Erdos1160

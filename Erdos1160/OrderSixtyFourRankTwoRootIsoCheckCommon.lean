module

public import Erdos1160.OrderOneHundredTwentyEightCertificates
public import Erdos1160.OrderSixtyFourRankTwoRootIsomData
public import Erdos1160.OrderSixtyFourRootIsoCheck

/-!
# Indexing the rank-two order-sixty-four isomorphism checks
-/

@[expose] public section

namespace Erdos1160

/-- Positions in the witness list whose source and representative differ. -/
def order64RankTwoRootIsoNonidentityIndices : Array (Fin 205) := #[
  5, 7, 9, 14, 18, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32,
  33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
  50, 55, 56, 57, 58, 59, 60, 63, 67, 69, 71, 73, 75, 83, 84,
  86, 88, 91, 93, 94, 95, 97, 101, 102, 103, 104, 106, 107, 108, 109,
  110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124,
  125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139,
  140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154,
  155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169,
  170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 184, 186, 187,
  188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202,
  203, 204
]

/-- The source certificate index of a witness. -/
def order64RankTwoRootIsoSource (r : Fin 205) : Fin 1060 :=
  (order64RankTwoRootIsomData[r.val]!).1

/-- The representative certificate index of a witness. -/
def order64RankTwoRootIsoTarget (r : Fin 205) : Fin 1060 :=
  order64RankTwoRepresentativeIndices[(order64RankTwoRootIsomData[r.val]!).2.1.val]!

/-- Check a numbered root isomorphism using the saved forward and inverse label maps. -/
def order64RankTwoRootIsoChecked (r : Fin 205) : Prop :=
  (order128Certificate (order64RankTwoRootIsoSource r)).RootIsoCheck
    (order128Certificate (order64RankTwoRootIsoTarget r))
    (order64RankTwoRootIsomData[r.val]!).2.2 order64RankTwoRootInverseData[r.val]!

instance (r : Fin 205) : Decidable (order64RankTwoRootIsoChecked r) := by
  unfold order64RankTwoRootIsoChecked
  infer_instance

end Erdos1160

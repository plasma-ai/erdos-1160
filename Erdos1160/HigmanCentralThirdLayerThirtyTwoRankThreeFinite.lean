module

public import Erdos1160.HigmanCentralThirdLayerThirtyTwoRankFourFinite
public import Erdos1160.HigmanCentralThirdLayerThirtyTwoRankThreeChart
public import Erdos1160.HigmanThirtyTwoRankThreeFiniteArithmetic

import Erdos1160.HigmanBinaryRankBoundedGaussian
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite bounds for the order-32 layer at maximum scalar rank three
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private theorem card_thirtyTwoRankThreeSupportedActions_le {d k : ℕ} (hk : 3 ≤ k) :
    Nat.card {A : Fin 4 → Fin d → Fin k → ZMod 2 // HasThirtyTwoRankThreeSupportedActions A} ≤
      2 ^ (9 * d + 3 * min 6 d) := by
  let X := {A : Fin 4 → Fin d → Fin k → ZMod 2 // HasThirtyTwoRankThreeSupportedActions A}
  let S := {A : Fin d → Fin k → ZMod 2 // HasBinaryArraySupport (min 6 d) 3 A}
  let T := {A : Fin d → Fin k → ZMod 2 // HasBinaryArraySupport d 3 A}
  let encode (A : X) : S × (Fin 3 → T) :=
    ⟨⟨A.val 0, A.property.1⟩, fun l => ⟨A.val l.succ, A.property.2 l⟩⟩
  have hinj : Function.Injective encode := by
    intro A B h
    apply Subtype.ext
    funext l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact congrArg (fun q : S × (Fin 3 → T) => q.1.val) h
    · exact congrArg (fun q : S × (Fin 3 → T) => (q.2 j).val) h
  calc
    _ ≤ Nat.card (S × (Fin 3 → T)) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card S * Nat.card T ^ 3 := by rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    _ ≤ 2 ^ (min 6 d * 3) * (2 ^ (d * 3)) ^ 3 := Nat.mul_le_mul
      (card_binaryArrays_with_support_le (min_le_right _ _) hk)
      (Nat.pow_le_pow_left (card_binaryArrays_with_support_le le_rfl hk) _)
    _ = _ := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega

private theorem card_thirtyTwoRankThreeExteriorActions_le {d k : ℕ} (hd : 3 ≤ d) (hk : 3 ≤ k) :
    Nat.card {A : Fin 4 → Fin d → Fin k → ZMod 2 // HasThirtyTwoRankThreeExteriorActions A} ≤
      2 ^ (16 + 12 * (d + k - 3)) := by
  let X := {A : Fin 4 → Fin d → Fin k → ZMod 2 // HasThirtyTwoRankThreeExteriorActions A}
  let T := {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost 3 A}
  let encode (A : X) : Fin 4 → T := fun l => ⟨A.val l, A.property.1 l⟩
  have hinj : Function.Injective encode := by
    intro A B h
    apply Subtype.ext
    funext l
    exact congrArg (fun q : Fin 4 → T => (q l).val) h
  have hT : Nat.card T ≤ 16 * 2 ^ (3 * (d + k - 3)) :=
    card_binaryRankBoundedArray_le_gaussian hd hk
  calc
    _ ≤ Nat.card (Fin 4 → T) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card T ^ 4 := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ (16 * 2 ^ (3 * (d + k - 3))) ^ 4 := Nat.pow_le_pow_left hT 4
    _ = _ := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_mul]
      congr 1
      omega

private theorem gWith_thirtyTwoRankThreeSupportedChart_le {d k : ℕ} (hd : 3 ≤ d) (hk : 3 ≤ k) :
    gWith (HasJointScalarChart d hk HasThirtyTwoRankThreeSupportedActions) (2 ^ ((5 + k) + d)) ≤
      2 ^ ((k + 5) * (d * (d + 1) / 2) + 5 * k + (9 * d + 3 * min 6 d) -
        (d.choose 3 - (d - 3).choose 3)) := by
  simpa only [Nat.sub_zero] using (gWith_jointScalarChart_le (s := 0) hd hk _
    (card_thirtyTwoRankThreeSupportedActions_le hk) (fun _ _ => ⟨0, Nat.zero_le _⟩))

private theorem gWith_thirtyTwoRankThreeExteriorChart_le {d k : ℕ} (hd : 3 ≤ d) (hk : 3 ≤ k) :
    gWith (HasJointScalarChart d hk HasThirtyTwoRankThreeExteriorActions) (2 ^ ((5 + k) + d)) ≤
      2 ^ ((k + 5) * (d * (d + 1) / 2) + 5 * k + (16 + 12 * (d + k - 3)) -
        (d.choose 3 - (d - 3).choose 3) - (d - 1).choose 2) := by
  apply gWith_jointScalarChart_le hd hk _ (card_thirtyTwoRankThreeExteriorActions_le hd hk)
  intro A hA
  obtain ⟨l, i, j, hj, h⟩ := hA.2
  exact ⟨l, choose_sub_one_two_le_finrank_range_restrictedJacobi_of_exterior hk
    (scalarArrayPairing (A l)) i j hj (by simpa only [scalarArrayPairing_apply_single] using h)⟩

/-- The order-32 family at maximum scalar rank three fits the finite rows
with 64 bits of reserve after summing both chart families. -/
theorem gWith_thirtyTwoMaximumScalarRankThree_le_finite {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith (HasCentralElementaryThirdLayerMaximumScalarRank 4 3) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 64) := by
  classical
  let u := twoGroupBound n / 4
  let B := Nat.clog 2 (n + 1)
  let E := u - (B + 65)
  let I := {i : Fin (n + 1) // 3 ≤ i.val ∧ i.val + 8 ≤ n}
  let Q (i : I) (G : FiniteGrp.{0}) :=
    let d := i.val.val
    let k := n - d - 5
    have hk : 3 ≤ k := by have := i.property.2; dsimp only [d, k]; omega
    HasJointScalarChart d hk HasThirtyTwoRankThreeSupportedActions G ∨
      HasJointScalarChart d hk HasThirtyTwoRankThreeExteriorActions G
  have hB : B + 65 ≤ u := by
    have h := (rankThreeThirtyTwoExponents_le_finite hlo hhi (d := 3) (k := n - 8)
      (by omega) (by decide) (by omega)).1
    dsimp only [B, u]
    omega
  have hI : Fintype.card I ≤ 2 ^ B := by
    have h := Fintype.card_le_of_injective (Subtype.val : I → Fin (n + 1)) Subtype.val_injective
    exact (h.trans_eq (Fintype.card_fin _)).trans (Nat.le_pow_clog (by decide) _)
  have hfixed (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ (E + 1) := by
    let d := i.val.val
    let k := n - d - 5
    have hd : 3 ≤ d := i.property.1
    have hk : 3 ≤ k := by have := i.property.2; dsimp only [k, d]; omega
    have hdk : d + k + 5 = n := by have := i.property.2; dsimp only [k, d]; omega
    have horder : (5 + k) + d = n := by omega
    let S := HasJointScalarChart d hk HasThirtyTwoRankThreeSupportedActions
    let T := HasJointScalarChart d hk HasThirtyTwoRankThreeExteriorActions
    let P (b : Bool) := if b then S else T
    have hsum := gWith_le_sum_of_order_cover P (n := 2 ^ n) (P := Q i) (fun G _ h => by
      change S G ∨ T G at h
      rcases h with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩)
    rw [Fintype.sum_bool] at hsum
    have hS : gWith S (2 ^ n) ≤ 2 ^ E := by
      have h := gWith_thirtyTwoRankThreeSupportedChart_le hd hk
      rw [horder] at h
      apply h.trans (Nat.pow_le_pow_right (by decide) ?_)
      have ha := (rankThreeThirtyTwoExponents_le_finite hlo hhi hdk hd hk).1
      dsimp only [E, B, u]
      omega
    have hT : gWith T (2 ^ n) ≤ 2 ^ E := by
      have h := gWith_thirtyTwoRankThreeExteriorChart_le hd hk
      rw [horder] at h
      apply h.trans (Nat.pow_le_pow_right (by decide) ?_)
      have ha := (rankThreeThirtyTwoExponents_le_finite hlo hhi hdk hd hk).2
      dsimp only [E, B, u]
      omega
    calc
      _ ≤ gWith S (2 ^ n) + gWith T (2 ^ n) := hsum
      _ ≤ 2 ^ E + 2 ^ E := Nat.add_le_add hS hT
      _ = _ := by rw [pow_succ, Nat.mul_two]
  calc
    _ ≤ ∑ i : I, gWith (Q i) (2 ^ n) := by
      apply gWith_le_sum_of_order_cover Q
      intro G hG h
      obtain ⟨d, k, hdk, hd, hk, hchart⟩ := thirtyTwoMaximumScalarRankThree_chart_cover hG h
      let i : I := ⟨⟨d, by omega⟩, hd, by change d + 8 ≤ n; omega⟩
      have he : k = n - d - 5 := by omega
      subst k
      exact ⟨i, by simpa only [Q, i] using hchart⟩
    _ ≤ ∑ _i : I, 2 ^ (E + 1) := Finset.sum_le_sum fun i _ => hfixed i
    _ = Fintype.card I * 2 ^ (E + 1) := by simp
    _ ≤ 2 ^ B * 2 ^ (E + 1) := Nat.mul_le_mul_right _ hI
    _ = 2 ^ (B + (E + 1)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)

/-- The rank-three and higher-rank counts together leave 29 bits of reserve. -/
theorem gWith_thirtyTwoScalarRankAtLeastThree_le_finite {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 3) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 29) := by
  let Q : Fin 3 → FiniteGrp.{0} → Prop := ![HasCentralElementaryThirdLayerMaximumScalarRank 4 3,
    HasCentralElementaryThirdLayerMaximumScalarRank 4 4, HasCentralElementaryThirdLayerScalarAtLeast 4 5]
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n)
    (P := HasCentralElementaryThirdLayerScalarAtLeast 4 3) (fun G _ h => by
      rcases centralElementaryThirdLayer_scalarAtLeast_cover (b := 4) h with h | h
      · obtain ⟨r, hr₃, hr₄, hr⟩ := h
        rcases (show r = 3 ∨ r = 4 by omega) with rfl | rfl
        · exact ⟨0, hr⟩
        · exact ⟨1, hr⟩
      · exact ⟨2, h⟩)
  rw [Fin.sum_univ_three] at hsum
  change gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 3) (2 ^ n) ≤
    gWith (HasCentralElementaryThirdLayerMaximumScalarRank 4 3) (2 ^ n) +
    gWith (HasCentralElementaryThirdLayerMaximumScalarRank 4 4) (2 ^ n) +
    gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 5) (2 ^ n) at hsum
  let u := twoGroupBound n / 4
  have hu : 31 ≤ u := by
    have h := (rankThreeThirtyTwoExponents_le_finite hlo hhi (d := 3) (k := n - 8)
      (by omega) (by decide) (by omega)).1
    dsimp only [u]
    omega
  have hsmall (a : ℕ) (ha : 31 ≤ a) : (2 : ℕ) ^ (u - a) ≤ 2 ^ (u - 31) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have htwo : (2 : ℕ) ^ (u - 64) + 2 ^ (u - 81) ≤ 2 ^ (u - 30) := by
    calc
      _ ≤ 2 ^ (u - 31) + 2 ^ (u - 31) := Nat.add_le_add (hsmall 64 (by decide)) (hsmall 81 (by decide))
      _ = _ := by rw [show u - 30 = u - 31 + 1 by omega, pow_succ, Nat.mul_two]
  have h₃ := gWith_thirtyTwoMaximumScalarRankThree_le_finite hlo hhi
  have h₄ := gWith_thirtyTwoMaximumScalarRankFour_le_finite hlo hhi
  have h₅ := gWith_thirtyTwoScalarRankAtLeastFive_le_finite hlo hhi
  calc
    _ ≤ 2 ^ (u - 64) + 2 ^ (u - 30) + 2 ^ (u - 81) := hsum.trans (Nat.add_le_add (Nat.add_le_add h₃ h₄) h₅)
    _ = 2 ^ (u - 30) + (2 ^ (u - 64) + 2 ^ (u - 81)) := by ac_rfl
    _ ≤ 2 ^ (u - 30) + 2 ^ (u - 30) := Nat.add_le_add_left htwo _
    _ = _ := by rw [show u - 29 = u - 30 + 1 by omega, pow_succ, Nat.mul_two]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_thirtyTwoMaximumScalarRankThree_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_thirtyTwoMaximumScalarRankThree_le_finite

/-- info: 'Erdos1160.Higman.gWith_thirtyTwoScalarRankAtLeastThree_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_thirtyTwoScalarRankAtLeastThree_le_finite

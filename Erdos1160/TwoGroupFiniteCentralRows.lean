module

public import Erdos1160.HigmanClassTwoGeometricMiddle
public import Erdos1160.HigmanThirdLayerRankOneUnion
public import Erdos1160.TwoGroupCentralSquaresThirdLayerTwo
public import Erdos1160.TwoGroupTable

/-!
# The central first-layer contribution to the first eight finite rows
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

private theorem rank_add_thirdLayer_le_of_card {G : Type*} [Group G] [Finite G] {n s : ℕ}
    (hG : Nat.card G = 2 ^ n)
    (hs : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s) :
    Group.rank G + s ≤ n := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  have hindex : R.index = 2 ^ Group.rank G :=
    index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hG)
  have hle : 2 ^ s ≤ Nat.card R := by
    rw [← hs]
    exact Subgroup.card_le_of_le (exponentTwoLayer_le R)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ (Group.rank G + s) = 2 ^ s * R.index := by rw [pow_add, hindex, mul_comm]
    _ ≤ Nat.card R * R.index := Nat.mul_le_mul_right _ hle
    _ = 2 ^ n := R.card_mul_index.trans hG

private theorem hasCentralElementarySquares_of_central_profile_zero {G : FiniteGrp.{0}}
    (h : HasCentralSquaresOfThirdLayerOrder 0 G) : Higman.HasCentralElementarySquares G := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let T := closure (Set.range fun g : G => g ^ 2)
  have hT : T ≤ R := by
    change closure (Set.range fun g : G => g ^ 2) ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    exact square_mem_exponentTwoLayer (mem_top g)
  have hc : exponentTwoLayer R = ⊥ := Subgroup.card_eq_one.mp h.2
  refine ⟨hT.trans h.1, fun x => ?_⟩
  have hs : (x : G) ^ 2 ∈ exponentTwoLayer R := square_mem_exponentTwoLayer (hT x.property)
  rw [hc, Subgroup.mem_bot] at hs
  exact Subtype.ext hs


private def centralProfileOneExponent (n d : ℕ) : ℕ :=
  Nat.clog 2 (d + 1) + d + (d + 1).choose 2 * (n - d - 2)

private def centralProfileLargeExponent (n d : ℕ) : ℕ :=
  let t := n - d
  Nat.clog 2 ((t + 1) ^ (t + 1)) + d * t + d.choose 2 * (t - 2)

private def centralPositiveProfileExponent (n d : ℕ) : ℕ :=
  max (centralProfileOneExponent n d) (centralProfileLargeExponent n d)

private def centralElementaryExponent (n : ℕ) : ℕ :=
  Nat.clog 2 (32 * ((n + 1) * (n + 1))) + Higman.classTwoGeometricMaximum n

private def centralProfileMaximum (n : ℕ) : ℕ :=
  max (centralElementaryExponent n) ((range (n + 1)).sup (centralPositiveProfileExponent n))

private def centralRowExponent (n : ℕ) : ℕ :=
  Nat.clog 2 ((n + 1) * (n + 1) + 1) + centralProfileMaximum n

private theorem centralElementarySquares_count_le_pow (n : ℕ) :
    gWith (fun G => Higman.HasCentralElementarySquares G) (2 ^ n) ≤ 2 ^ centralElementaryExponent n := by
  calc
    _ ≤ 32 * ((n + 1) * (n + 1)) * 2 ^ Higman.classTwoGeometricMaximum n :=
      Higman.central_elementary_square_count_le_geometric_max n
    _ ≤ 2 ^ Nat.clog 2 (32 * ((n + 1) * (n + 1))) * 2 ^ Higman.classTwoGeometricMaximum n :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add]; rfl

private theorem central_positive_profile_count_le_pow {n : ℕ} (d : Fin (n + 1)) {s : ℕ}
    (hs : 0 < s) :
    gWith (fun G => Group.rank G = d.val ∧ HasCentralSquaresOfThirdLayerOrder s G) (2 ^ n) ≤
      2 ^ centralPositiveProfileExponent n d.val := by
  let t := n - d.val
  have hdt : d.val + t = n := Nat.add_sub_of_le (Nat.le_of_lt_succ d.isLt)
  by_cases h1 : s = 1
  · subst s
    have hc := rank_centralSquares_thirdLayerTwo_classes_le d.val t
    rw [hdt] at hc
    calc
      _ ≤ (d.val + 1) * 2 ^ (d.val + (d.val + 1).choose 2 * (t - 2)) := hc
      _ ≤ 2 ^ Nat.clog 2 (d.val + 1) * 2 ^ (d.val + (d.val + 1).choose 2 * (t - 2)) :=
        Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
      _ = 2 ^ centralProfileOneExponent n d.val := by
        rw [← pow_add]; congr 1; simp only [centralProfileOneExponent, t, Nat.add_assoc]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  · have htwo : 2 ≤ s := by omega
    have hc := rank_centralSquares_thirdLayer_classes_le d.val t s
    rw [hdt] at hc
    calc
      _ ≤ (t + 1) ^ (t + 1) * 2 ^ (d.val * t + d.val.choose 2 * (t - s)) := hc
      _ ≤ 2 ^ Nat.clog 2 ((t + 1) ^ (t + 1)) * 2 ^ (d.val * t + d.val.choose 2 * (t - 2)) := by
        refine Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_right (by decide) ?_)
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left htwo _)) _
      _ = 2 ^ centralProfileLargeExponent n d.val := by
        rw [← pow_add]; congr 1; simp only [centralProfileLargeExponent, t, Nat.add_assoc]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (le_max_right _ _)

private def CentralProfile (n : ℕ) (i : Option (Fin (n + 1) × Fin (n + 1)))
    (G : FiniteGrp.{0}) : Prop :=
  match i with
  | none => Higman.HasCentralElementarySquares G
  | some (d, s) => Group.rank G = d.val ∧ HasCentralSquaresOfThirdLayerOrder (s.val + 1) G

private theorem central_firstLayer_classes_le_centralRowExponent (n : ℕ) :
    gWith (fun G => exponentTwoLayer (⊤ : Subgroup G) ≤ center G) (2 ^ n) ≤ 2 ^ centralRowExponent n := by
  classical
  have hcover := Higman.gWith_le_sum_of_order_cover (CentralProfile n)
    (P := fun G => exponentTwoLayer (⊤ : Subgroup G) ≤ center G) (n := 2 ^ n) (by
      intro G hG hcentral
      let R := exponentTwoLayer (⊤ : Subgroup G)
      have hdvd : Nat.card (exponentTwoLayer R) ∣ 2 ^ n :=
        hG ▸ card_subgroup_dvd_card (exponentTwoLayer R)
      obtain ⟨s, hs, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      rcases s with _ | s
      · exact ⟨none, hasCentralElementarySquares_of_central_profile_zero ⟨hcentral, hcard⟩⟩
      · have hds := rank_add_thirdLayer_le_of_card hG hcard
        exact ⟨some (⟨Group.rank G, by omega⟩, ⟨s, by omega⟩), rfl, hcentral, hcard⟩)
  have hrow (i : Option (Fin (n + 1) × Fin (n + 1))) :
      gWith (CentralProfile n i) (2 ^ n) ≤ 2 ^ centralProfileMaximum n := by
    rcases i with _ | ⟨d, s⟩
    · exact (centralElementarySquares_count_le_pow n).trans
        (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    · have hb : centralPositiveProfileExponent n d.val ≤
          (range (n + 1)).sup (centralPositiveProfileExponent n) :=
        Finset.le_sup (f := centralPositiveProfileExponent n) (mem_range.mpr d.isLt)
      exact (central_positive_profile_count_le_pow d (Nat.succ_pos s.val)).trans
        (Nat.pow_le_pow_right (by decide) (hb.trans (le_max_right _ _)))
  calc
    _ ≤ ∑ i, gWith (CentralProfile n i) (2 ^ n) := hcover
    _ ≤ ∑ _i : Option (Fin (n + 1) × Fin (n + 1)), 2 ^ centralProfileMaximum n :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = ((n + 1) * (n + 1) + 1) * 2 ^ centralProfileMaximum n := by
      simp
    _ ≤ 2 ^ Nat.clog 2 ((n + 1) * (n + 1) + 1) * 2 ^ centralProfileMaximum n :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add]; rfl

private theorem central_row_budget_certificate :
    ∀ n : Fin 55, 47 ≤ n.val → centralRowExponent n.val ≤ twoGroupBound n.val / 4 - 2 := by
  decide +kernel

/-- The central first-layer family fits rows 47 through 54 with two bits in reserve. -/
theorem central_firstLayer_classes_le_row_budget_through_54 (n : ℕ) (hn : 47 ≤ n)
    (hn' : n ≤ 54) :
    gWith (fun G => exponentTwoLayer (⊤ : Subgroup G) ≤ center G) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 2) :=
  (central_firstLayer_classes_le_centralRowExponent n).trans
    (Nat.pow_le_pow_right (by decide) (central_row_budget_certificate ⟨n, by omega⟩ hn))

/-- The central first-layer family fits the first five finite rows with two bits in reserve. -/
theorem central_firstLayer_classes_le_row_budget (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith (fun G => exponentTwoLayer (⊤ : Subgroup G) ≤ center G) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 2) :=
  central_firstLayer_classes_le_row_budget_through_54 n hn (hn'.trans (by decide))

end Erdos1160

/-- info: 'Erdos1160.central_firstLayer_classes_le_row_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.central_firstLayer_classes_le_row_budget

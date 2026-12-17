module

public import Erdos1160.HigmanSimsTwoWedgeFirstTable
public import Erdos1160.HigmanSimsLargeLeastCore
import all Erdos1160.HigmanSimsLargeLeastCore

/-!
# Count binary groups with a least core above one third of the second rank
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

theorem gWith_simsTwoWedgeProfilePower_le {R : Type} [Group R] [Finite R]
    [Group.IsNilpotent R] (V : P.Witness R) (q : ℕ) (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    let r := P.layout.layerSize 2
    gWith (fun G => ∃ W : P.Witness G, W.chart.power = V.chart.power ∧
      HasSimsTwoWedgeLeadingSpan W.chart.firstBinaryTable q) (2 ^ m) ≤
      2 ^ ((r ^ 2 + 4 * P.layout.layerSize 1 * q + (r - q) * (P.layout.layerSize 1).choose 2) +
        (P.sites.leadingTailCost P.radixExponent +
          ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost V.chart.actual (j + 1))) := by
  intro r
  let tables : Set (SimsFirstBinaryTable P.layout) := {A | HasSimsTwoWedgeLeadingSpan A q}
  let anchor : SimsCurrentWitness P.sites V.chart 0 :=
    { carrier := R
      chart := V.chart
      prior := SimsStoredChartPrefix.zero_of_blocks_power (fun _ _ _ => rfl) rfl
      boundedPower := V.boundedPower
      bounded := fun p q _ => V.boundedBracket p q
      second := V.second
      third := V.third }
  have hr (j : Fin (P.layout.layerSize 2)) : V.chart.actual.radixExponent 2 j = 1 := by
    rw [V.radix]
    exact h₂ j
  refine (gWith_le_simsRestrictedFirstTables_of_cover tables hr P.breadth anchor V.breadth
    _ c P.2.1.val.property ?_).trans ?_
  · rintro G _ ⟨W, hpower, htable⟩
    have hpre : SimsStoredChartPrefix W.chart V.chart (Finset.univ.sup P.layout.weight + 1) 0 :=
      SimsStoredChartPrefix.zero_of_blocks_power
        (fun j _ _ => congrArg List.ofFn (congrFun (W.radix.trans V.radix.symm) j)) hpower
    exact ⟨W.chart, hpre, W.boundedPower, fun p q _ => W.boundedBracket p q, W.second, W.third,
      htable, W.breadth⟩
  · rw [show anchor.chart.actual = V.chart.actual from rfl, V.radix]
    exact (Nat.mul_le_mul_right _ (card_simsTwoWedgeLeadingMatrices_le (P.layout.layerSize 1) r q)).trans_eq
      (pow_add _ _ _).symm

/-- After paying two more covectors per distinguished row, the complete
power array and all remaining bracket digits use their checked budgets. -/
theorem gWith_simsTwoWedgeOuterProfile_le {R : Type} [Group R] [Finite R] (V : P.Witness R)
    (q : ℕ) (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    gWith (fun G => ∃ W : P.Witness G, HasSimsTwoWedgeLeadingSpan W.chart.firstBinaryTable q) (2^m) ≤
      2^(simsPowerArrayExponent P.layout P.radixExponent c+(V.decomposableBracketExponent q+2*d*q)) := by
  apply gWith_simsOuterProfilePowerUnion_le P (fun _ W => HasSimsTwoWedgeLeadingSpan W.chart.firstBinaryTable q)
  intro G hG W _
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  rw [← W.decomposableBracketExponent_eq V q]
  refine (gWith_simsTwoWedgeProfilePower_le W q h₂).trans_eq ?_
  unfold SimsOuterProfile.Witness.decomposableBracketExponent
  rw [P.2.1.property]
  congr 1
  ring

/-- The binary first two layers of the two-wedge least-core family. There is no
restriction on the heights or radices of the later layers. -/
structure SimsTwoWedgeLeastCoreShape {m d c : ℕ} (P : SimsOuterProfile m d c) : Prop where
  rank : 5 * (m - d) ≤ 3 * d
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  core : 96 ≤ P.coreSize
  gap : P.layout.layerSize 2 + 10 ≤ 3 * (P.coreSize - 1)

/-- An outer profile in the large-core count keeps the size of the
intrinsic least Sims core of the group. -/
def HasSimsTwoWedgeLeastCoreProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : Fin (m + 1)) (c : {j : Fin (m + 1) // 3 ≤ j.val})
    (P : SimsOuterProfile m d.val c.val.val) (_W : P.Witness G) (S : SimsPrescribedFirstSecond G),
    SimsTwoWedgeLeastCoreShape P ∧ P.coreSize = S.flag.length

theorem HasSimsLargeLeastCoreProfile.twoWedge {m : ℕ} {G : FiniteGrp.{0}}
    (h : HasSimsLargeLeastCoreProfile m G) : HasSimsTwoWedgeLeastCoreProfile m G := by
  obtain ⟨d, c, P, W, S, hP, hcore⟩ := h
  exact ⟨d, c, P, W, S, ⟨hP.rank, hP.binaryFirst, hP.binarySecond, hP.core,
    by have := hP.gap; have := hP.core; omega⟩, hcore⟩

private theorem leastCore_twoWedge {m d c : ℕ} {P : SimsOuterProfile m d c}
    {G : Type*} [Group G] [Finite G] {W : P.Witness G} (D : W.BinaryLeadingData)
    (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize = S.flag.length)
    (hgap : P.layout.layerSize 2 + 10 ≤ 3 * (P.coreSize - 1)) :
    P.coreSize - 2 ≤ P.layout.layerSize 2 ∧
      HasSimsTwoWedgeLeadingSpan W.chart.firstBinaryTable (P.coreSize - 2) := by
  obtain ⟨_, π₂, _, hπ₂, _⟩ := D.exists_intrinsicProjections S
  let : Module.Finite 𝔽₂ (OrdinaryLeadingSpace G) := Module.Finite.of_basis S.basis
  have hr := LinearMap.finrank_le_finrank_of_surjective hπ₂
  change Module.finrank 𝔽₂ (OrdinaryLeadingSpace G) ≤
    Module.finrank 𝔽₂ (Fin (P.layout.layerSize 2) → 𝔽₂) at hr
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  have hs := S.isFlag.length_le_rank_add_one
  rw [← hcore] at hs
  have hspan : Submodule.span 𝔽₂ {w | ∃ x y, D.pairing x y = w} = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 2))).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨_, _, D.pivot i⟩
  have hc := hasSimsTwoWedgeLeadingSpan_of_leastCore D.pairing
    (Pi.basisFun 𝔽₂ _) (Pi.basisFun 𝔽₂ _) D.alternating hspan
    (D.coreSize_le_finrank_of_spanning S hcore) hgap
  rw [← D.firstBinaryTable_eq] at hc
  exact ⟨by omega, hc⟩

/-- All realized two-wedge least-core profiles in this rank range fit one
effective Higman allowance, including the choices of rank and outer profile. -/
theorem gWith_simsTwoWedgeLeastCoreProfile_le_higman {m : ℕ} (hm : 100 ≤ m) :
    (gWith (HasSimsTwoWedgeLeastCoreProfile m) (2 ^ m) : ℝ) ≤ 2 ^ (higmanExponent (m + 1) - m) := by
  classical
  let C := {j : Fin (m + 1) // 3 ≤ j.val}
  let : Fintype C := Fintype.ofFinite _
  let T := (d : Fin (m + 1)) × (c : C) × SimsOuterProfile m d.val c.val.val
  let I := {p : T // ∃ (G : FiniteGrp.{0}) (W : p.2.2.Witness G) (S : SimsPrescribedFirstSecond G),
    Nat.card G = 2 ^ m ∧ SimsTwoWedgeLeastCoreShape p.2.2 ∧ p.2.2.coreSize = S.flag.length}
  let : Fintype I := Fintype.ofFinite _
  let F (i : I) (G : FiniteGrp.{0}) := ∃ W : i.val.2.2.Witness G,
    HasSimsTwoWedgeLeadingSpan W.chart.firstBinaryTable (i.val.2.2.coreSize - 2)
  let B : ℝ := 2 / 27 * m ^ 3 - (7 / 2) * m ^ 2
  have hcount (i : I) : (gWith (F i) (2 ^ m) : ℝ) ≤ 2 ^ B := by
    let d := i.val.1.val
    let c := i.val.2.1.val.val
    let P := i.val.2.2
    let q := P.coreSize - 2
    obtain ⟨G, W, S, hG, hP, hcore⟩ := i.property
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    obtain ⟨D⟩ := W.nonempty_binaryLeadingData hP.binaryFirst hP.binarySecond
    have hq := (leastCore_twoWedge D S hcore hP.gap).1
    change q ≤ P.layout.layerSize 2 at hq
    have hd : d ≤ m := Nat.le_of_lt_succ i.val.1.isLt
    have hr : P.layout.layerSize 2 ≤ m - d := by
      have hr' := first_second_size_le P (i.val.2.1.property.trans' (by decide : 2 ≤ 3))
      omega
    have hB := largeCoreBracketExponent_le (r := P.layout.layerSize 2) (s := P.coreSize)
      hm hd hr hP.rank hP.core hq
    have hb := (Nat.cast_le (α := ℝ)).2
      (W.decomposableBracketExponent_le_height q hP.binaryFirst hP.binarySecond)
    have hp := (Nat.cast_le (α := ℝ)).2 P.powerArrayExponent_le_sq
    have he : (↑(simsPowerArrayExponent P.layout P.radixExponent c + (W.decomposableBracketExponent q + 2*d*q)) : ℝ) ≤ B := by
      push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      push_cast only [Nat.cast_pow] at hp
      have hdq : d + q ≤ m := by omega
      have hdq' : (d:ℝ)+q ≤ m := by exact_mod_cast hdq
      have hsum : ((d:ℝ)+q)^2 ≤ (m:ℝ)^2 := by
        rw [sq,sq]
        exact mul_le_mul hdq' hdq' (by positivity) (by positivity)
      dsimp only [B]
      nlinarith only [hB,hb,hp,hsum,sq_nonneg ((d:ℝ)-q)]
    have hn := gWith_simsTwoWedgeOuterProfile_le W q hP.binarySecond
    have hcast : (gWith (F i) (2 ^ m) : ℝ) ≤
        (2 : ℝ) ^ (↑(simsPowerArrayExponent P.layout P.radixExponent c + (W.decomposableBracketExponent q + 2*d*q)) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hn
    exact hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
  have hC : Nat.card C ≤ m + 1 := by
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq (Nat.card_fin (m + 1))
  have hcardT : Nat.card T ≤ (m + 1) * ((m + 1) * 2 ^ (2 * m ^ 2 + 5 * m)) := by
    dsimp only [T]
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _d : Fin (m + 1), (m + 1) * 2 ^ (2 * m ^ 2 + 5 * m) := by
        apply Finset.sum_le_sum
        intro d _
        rw [Nat.card_sigma]
        calc
          _ ≤ ∑ _c : C, 2 ^ (2 * m ^ 2 + 5 * m) := by
            apply Finset.sum_le_sum
            intro c _
            exact card_simsOuterProfile_le_quad_of_cutoff c.property
              (Nat.le_of_lt_succ c.val.isLt) (Nat.le_of_lt_succ d.isLt)
          _ = Nat.card C * 2 ^ (2 * m ^ 2 + 5 * m) := by simp [Nat.card_eq_fintype_card]
          _ ≤ _ := Nat.mul_le_mul_right _ hC
      _ = _ := by simp
  have hcard : Nat.card I ≤ 2 ^ (3 * m ^ 2) := by
    refine ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hcardT).trans ?_
    have hchoice : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    refine (Nat.mul_le_mul hchoice (Nat.mul_le_mul_right _ hchoice)).trans ?_
    simp only [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hlin := Nat.mul_le_mul_right m (by omega : 7 ≤ m)
    rw [← pow_two] at hlin
    omega
  have hcast : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ (3 * (m : ℝ) ^ 2) := by
    have h := (Nat.cast_le (α := ℝ)).2 hcard
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h
    push_cast at h
    exact h
  have hsum : gWith (HasSimsTwoWedgeLeastCoreProfile m) (2 ^ m) ≤ ∑ i, gWith (F i) (2 ^ m) := by
    apply gWith_le_sum_of_order_cover
    rintro G hG ⟨d, c, P, W, S, hP, hcore⟩
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    obtain ⟨D⟩ := W.nonempty_binaryLeadingData hP.binaryFirst hP.binarySecond
    exact ⟨⟨⟨d, c, P⟩, G, W, S, hG, hP, hcore⟩, W, (leastCore_twoWedge D S hcore hP.gap).2⟩
  calc
    _ ≤ ∑ i, (gWith (F i) (2 ^ m) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : I, (2 : ℝ) ^ B := Finset.sum_le_sum fun i _ => hcount i
    _ = (Nat.card I : ℝ) * 2 ^ B := by simp [Nat.card_eq_fintype_card]
    _ ≤ (2 : ℝ) ^ (3 * (m : ℝ) ^ 2) * 2 ^ B := mul_le_mul_of_nonneg_right hcast (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold higmanExponent
      dsimp only [B]
      push_cast
      have hm' : (100 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm') (by positivity : (0 : ℝ) ≤ m), hm']

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsTwoWedgeLeastCoreProfile_le_higman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsTwoWedgeLeastCoreProfile_le_higman

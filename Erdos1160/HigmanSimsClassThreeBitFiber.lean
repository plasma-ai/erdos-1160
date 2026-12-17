module

public import Erdos1160.HigmanSimsActualWeightChart
public import Erdos1160.HigmanSimsHallWittComparison
public import Erdos1160.PrimeRelativeMarkedEquiv
public import Erdos1160.ThirdLayerCommutatorPairing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite

meta import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

abbrev SimsPilotThird (G : Type*) [Group G] := (⊤ : Subgroup G).lowerCentralSeries 2

abbrev SimsPilotTable := Fin 3 → Fin 2 → Fin 2

/-- The zero cell of the leading bracket and the two ordered defining lifts
are the only leading fields used to recover the omitted bit. -/
structure SimsPilotMarking (G : Type*) [Group G] where
  x : Fin 3 → G
  y : Fin 2 → commutator G
  z : SimsPilotThird G
  z_ne_one : z ≠ 1
  third_card : Nat.card (SimsPilotThird G) = 2
  first_pair : (y 0 : G) / inverseFirstCommutator (x 0) (x 1) ∈ SimsPilotThird G
  second_pair : (y 1 : G) / inverseFirstCommutator (x 1) (x 2) ∈ SimsPilotThird G
  zero_pair : inverseFirstCommutator (x 2) (x 0) ∈ SimsPilotThird G

variable {G : Type*} [Group G]

/-- With a single top generator, a bounded coefficient is the exponent 0 or 1. -/
def SimsPilotMarking.Realizes (X : SimsPilotMarking G) (t : SimsPilotTable) : Prop :=
  ∀ k j, inverseFirstCommutator (X.y j : G) (X.x k) = (X.z : G) ^ (t k j).val

noncomputable def simsPilotBit (u : G) : Fin 2 := by
  classical
  exact if u = 1 then 0 else 1

theorem SimsPilotMarking.pow_bit (X : SimsPilotMarking G) {u : G}
    (hu : u ∈ SimsPilotThird G) : (X.z : G) ^ (simsPilotBit u).val = u := by
  classical
  by_cases h : u = 1
  · simp [simsPilotBit, h]
  have hu' : (⟨u, hu⟩ : SimsPilotThird G) ≠ 1 := fun he => h (congrArg Subtype.val he)
  obtain ⟨_, _, huniq⟩ := (Nat.card_eq_two_iff' (1 : SimsPilotThird G)).mp X.third_card
  have hz : X.z = ⟨u, hu⟩ := (huniq _ X.z_ne_one).trans (huniq _ hu').symm
  simpa [simsPilotBit, h] using congrArg Subtype.val hz

theorem SimsPilotMarking.realizes_canonical (X : SimsPilotMarking G) :
    X.Realizes (fun k j => simsPilotBit (inverseFirstCommutator (X.y j : G) (X.x k))) := by
  intro k j
  apply Eq.symm
  apply X.pow_bit
  exact commutator_mem_commutator ((commutator G).inv_mem (X.y j).property) (mem_top _)

private theorem pilot_single_stored_word {H : Type*} [Group H] {n : ℕ}
    (x : Fin n → H) (c : Fin n → ℕ) (z : Fin n) (hs : ∀ a, a ≠ z → c a = 0)
    (ord : List (Fin n)) (hn : ord.Nodup) :
    evalPowerWord x (simsStoredCoefficientWord ord c) =
      if z ∈ ord then x z ^ c z else 1 := by
  have hcons (a : Fin n) (l : List (Fin n)) :
      evalPowerWord x (simsStoredCoefficientWord (a :: l) c) =
        x a ^ c a * evalPowerWord x (simsStoredCoefficientWord l c) := by
    by_cases h : c a = 0 <;> simp [simsStoredCoefficientWord, evalPowerWord, h]
  induction ord with
  | nil => simp [simsStoredCoefficientWord, evalPowerWord]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    rw [hcons, ih hl]
    by_cases h : a = z
    · subst a
      simp [ha]
    · simp [Ne.symm h, hs a h]

/-- A weight-two by weight-one stored row in a chart with one top mark
evaluates to that mark to the recorded bounded exponent. -/
theorem SimsPilotMarking.realizes_stored (X : SimsPilotMarking G)
    {n : ℕ} {layout : SimsWeightChartLayout n 1} {ord : List (Fin n)}
    (chart : SimsStoredWeightChart G layout ord)
    (topMark : Fin n) (lower : Fin 2 → Fin n) (core : Fin 3 → Fin n)
    (hord : ord.Nodup) (hmem : topMark ∈ ord)
    (hweight : ∀ a, 3 ≤ layout.weight a → a = topMark)
    (hlowerWeight : ∀ j, layout.weight (lower j) = 2)
    (hcoreWeight : ∀ k, layout.weight (core k) = 1)
    (htop : (chart.actual.mark topMark : G) = (X.z : G))
    (hlower : ∀ j, (chart.actual.mark (lower j) : G) = (X.y j : G))
    (hcore : ∀ k, (chart.actual.mark (core k) : G) = X.x k)
    (hbound : ∀ k j, chart.bracket (lower j) (core k) topMark < 2) :
    X.Realizes (fun k j => ⟨chart.bracket (lower j) (core k) topMark, hbound k j⟩) := by
  intro k j
  have hlt : lower j < core k := by
    apply lt_of_not_ge
    intro hle
    have h := layout.antitone_weight hle
    rw [hlowerWeight, hcoreWeight] at h
    exact (by decide : ¬ (2 ≤ 1)) h
  have hs (a : Fin n) (ha : a ≠ topMark) : chart.bracket (lower j) (core k) a = 0 := by
    apply chart.bracket_weight
    rw [hlowerWeight, hcoreWeight]
    exact lt_of_not_ge (fun h => ha (hweight a h))
  have hword := pilot_single_stored_word chart.actual.mark
    (chart.bracket (lower j) (core k)) topMark hs ord hord
  rw [ite_eq_left hmem] at hword
  have he := chart.bracket_realized (lower j) (core k) hlt
  rw [hword] at he
  have hG := congrArg (simsWeightSubgroup G 1).subtype he
  simpa only [inverseFirstCommutator, map_commutatorElement, map_inv, map_pow,
    Subgroup.subtype_apply, hlower, hcore, htop] using hG

private theorem pilot_digit_zero_iff (X : SimsPilotMarking G) (t : SimsPilotTable)
    (ht : X.Realizes t) (k : Fin 3) (j : Fin 2) :
    t k j = 0 ↔ inverseFirstCommutator (X.y j : G) (X.x k) = 1 := by
  have hz : (X.z : G) ≠ 1 := fun h => X.z_ne_one (Subtype.ext h)
  rw [ht k j]
  generalize t k j = d
  fin_cases d <;> simp [hz]

private theorem pilot_commute_of_same_lift {u v g : G} (h : u / v ∈ center G) :
    Commute u g ↔ Commute v g := by
  have hc : Commute (u / v) g := (mem_center_iff.mp h g).symm
  constructor
  · intro hu
    have he : (u / v)⁻¹ * u = v := by simp [div_eq_mul_inv, mul_assoc]
    simpa only [he] using hc.inv_left.mul_left hu
  · intro hv
    simpa only [div_mul_cancel] using hc.mul_left hv

private theorem pilot_zero_iff_raw {u v x : G} (h : u / v ∈ center G) :
    inverseFirstCommutator u x = 1 ↔ ⁅v, x⁻¹⁆ = 1 := by
  rw [inverseFirstCommutator, commutatorElement_eq_one_iff_commute,
    commutatorElement_eq_one_iff_commute, Commute.inv_left_iff]
  exact pilot_commute_of_same_lift h

/-- Hall-Witt for ordinary lower-central weight three. The identity character
reads actual values in the central third subgroup. -/
private theorem pilot_cyclic (X : SimsPilotMarking G) (a b c : G) :
    ⁅⁅a, b⁆, c⁆ * ⁅⁅b, c⁆, a⁆ * ⁅⁅c, a⁆, b⁆ = 1 := by
  let K := SimsPilotThird G
  have hcent : K ≤ center G := normal_card_two_le_center K X.third_card
  let : CommGroup K :=
    { (inferInstance : Group K) with
      mul_comm := fun u v => Subtype.ext (mem_center_iff.mp (hcent v.property) (u : G)) }
  have hbr : ⁅commutator G, ⊤⁆ ≤ K := le_rfl
  have hinv (p : G) (s : K) : (MulAut.conjNormal p s : K) = s := by
    apply Subtype.ext
    change p * (s : G) * p⁻¹ = (s : G)
    rw [mem_center_iff.mp (hcent s.property) p, mul_assoc, mul_inv_cancel, mul_one]
  have h := simsComparison_hallWitt (R := commutator G) (S := K) le_rfl hbr
    (MonoidHom.id K) hinv a b c
  exact congrArg (fun w : K => (w : G)) h

/-- For every realization of the pilot data, the omitted bit is the earlier
bit on the other defining pair. Arbitrary central changes of either defining
lift and both occurrences of the inverse-first convention are allowed. -/
theorem SimsPilotMarking.omitted_eq (X : SimsPilotMarking G) (t : SimsPilotTable)
    (ht : X.Realizes t) : t 2 0 = t 0 1 := by
  have hc := normal_card_two_le_center (SimsPilotThird G) X.third_card
  have hzero : ⁅inverseFirstCommutator (X.x 2) (X.x 0), (X.x 1)⁻¹⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr ((mem_center_iff.mp (hc X.zero_pair) _).symm)
  have hprod := pilot_cyclic X (X.x 0)⁻¹ (X.x 1)⁻¹ (X.x 2)⁻¹
  change ⁅inverseFirstCommutator (X.x 0) (X.x 1), (X.x 2)⁻¹⁆ *
    ⁅inverseFirstCommutator (X.x 1) (X.x 2), (X.x 0)⁻¹⁆ *
    ⁅inverseFirstCommutator (X.x 2) (X.x 0), (X.x 1)⁻¹⁆ = 1 at hprod
  rw [hzero, mul_one] at hprod
  have hiff :
      ⁅inverseFirstCommutator (X.x 0) (X.x 1), (X.x 2)⁻¹⁆ = 1 ↔
      ⁅inverseFirstCommutator (X.x 1) (X.x 2), (X.x 0)⁻¹⁆ = 1 := by
    constructor
    · intro h
      simpa only [h, one_mul] using hprod
    · intro h
      simpa only [h, mul_one] using hprod
  have hbit : t 2 0 = 0 ↔ t 0 1 = 0 :=
    (pilot_digit_zero_iff X t ht 2 0).trans ((pilot_zero_iff_raw (hc X.first_pair)).trans
      (hiff.trans ((pilot_zero_iff_raw (hc X.second_pair)).symm.trans
        (pilot_digit_zero_iff X t ht 0 1).symm)))
  generalize t 2 0 = u at hbit ⊢
  generalize t 0 1 = v at hbit ⊢
  fin_cases u <;> fin_cases v <;> simp_all

/-- A realized array in any small group with these charged leading data. -/
def SimsPilotRealized (t : SimsPilotTable) : Prop :=
  ∃ (G : Type) (inst : Group G) (X : @SimsPilotMarking G inst),
    @SimsPilotMarking.Realizes G inst X t

def simsPilotSelected (t : SimsPilotTable) : Fin 5 → Fin 2 :=
  ![t 0 0, t 0 1, t 1 0, t 1 1, t 2 1]

theorem simsPilotSelected_injective :
    Function.Injective (fun t : {t // SimsPilotRealized t} => simsPilotSelected t.val) := by
  intro t u h
  obtain ⟨G, instG, X, hX⟩ := t.property
  obtain ⟨H, instH, Y, hY⟩ := u.property
  let : Group G := instG
  let : Group H := instH
  have h00 : t.val 0 0 = u.val 0 0 := congrFun h 0
  have h01 : t.val 0 1 = u.val 0 1 := congrFun h 1
  have h10 : t.val 1 0 = u.val 1 0 := congrFun h 2
  have h11 : t.val 1 1 = u.val 1 1 := congrFun h 3
  have h21 : t.val 2 1 = u.val 2 1 := congrFun h 4
  have h20 := (X.omitted_eq t.val hX).trans (h01.trans (Y.omitted_eq u.val hY).symm)
  apply Subtype.ext
  funext k j
  fin_cases k <;> fin_cases j <;> assumption

/-- Across every realization the five selected bits allow at most 32 arrays. -/
theorem card_simsPilotRealized_le : Nat.card {t // SimsPilotRealized t} ≤ 32 := by
  calc
    _ ≤ Nat.card (Fin 5 → Fin 2) := Nat.card_le_card_of_injective _ simsPilotSelected_injective
    _ = 32 := by
      rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
      decide

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_simsPilotRealized_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsPilotRealized_le

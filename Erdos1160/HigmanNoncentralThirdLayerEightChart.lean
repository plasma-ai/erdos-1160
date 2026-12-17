module

public import Erdos1160.HigmanTriangularWordPresentation
public import Erdos1160.HigmanCentralThirdLayerChart

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- Binary relative relators when the four lower layers have dimensions
one, two, `k`, and `d`. -/
structure NoncentralEightRelatorData (d k : ℕ) where
  coeff : Idx d → CentralThirdLayerCoordinate k 3
  lowerSquare : Fin k → Fin 3 → ZMod 2
  lowerComm : {p : Idx k // p.val.1 < p.val.2} → ZMod 2
  action : Fin d → Fin k → Fin 3 → ZMod 2
  baseAction : Fin d → Fin 2 → ZMod 2
  baseSquare : Fin 2 → ZMod 2

/-- Relative relators in a chart with a central fourth layer of order two
and an abelian third layer of order eight. -/
structure NoncentralEightChart {d k : ℕ} (c : NoncentralEightRelatorData d k)
    (G : Type*) [Group G] where
  z : Fin 3 → G
  y : Fin k → G
  x : Fin d → G
  central_z0 : z 0 ∈ center G
  z0_square : z 0 ^ 2 = 1
  third_commute : ∀ i j, Commute (z i) (z j)
  third_square : ∀ i : Fin 2, z i.succ ^ 2 = z 0 ^ (c.baseSquare i).val
  lower_third_commute : ∀ i j, Commute (y i) (z j)
  lower_comm : ∀ p : {p : Idx k // p.val.1 < p.val.2},
    ⁅y p.val.val.2, y p.val.val.1⁆ = z 0 ^ (c.lowerComm p).val
  lower_square : ∀ j, y j ^ 2 = bitWord z (c.lowerSquare j)
  base_action_eq : ∀ i (j : Fin 2), ⁅x i, z j.succ⁆ = z 0 ^ (c.baseAction i j).val
  action_eq : ∀ i j, ⁅x i, y j⁆ = bitWord z (c.action i j)
  upper_square : ∀ i, x i ^ 2 = centralThirdLayerWord z y (c.coeff ⟨(i, i), le_rfl⟩)
  upper_comm : ∀ p : Idx d, p.val.1 < p.val.2 →
    ⁅x p.val.2, x p.val.1⁆ = centralThirdLayerWord z y (c.coeff p)
  generators : closure (Set.range (centralThirdLayerGenerators z y x)) = ⊤

private def lowerBits {d k : ℕ} (a : CentralThirdLayerCoordinate k 3) : Fin ((3 + k) + d) → ZMod 2 :=
  Fin.append (Fin.append a.2 a.1) 0

private def bottomBits {d k : ℕ} (a : Fin 3 → ZMod 2) : Fin ((3 + k) + d) → ZMod 2 :=
  lowerBits (0, a)

private def centralBit {d k : ℕ} (a : ZMod 2) : Fin ((3 + k) + d) → ZMod 2 :=
  bottomBits (Fin.cons a 0)

private theorem lowerBits_supported {d k : ℕ} (a : CentralThirdLayerCoordinate k 3)
    (i : Fin ((3 + k) + d)) (hi : 3 + k ≤ i.val) : lowerBits a i = 0 := by
  refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) i hi
  · exact False.elim (not_le_of_gt j.isLt hj)
  · simp [lowerBits]

private theorem bottomBits_supported {d k : ℕ} (a : Fin 3 → ZMod 2)
    (i : Fin ((3 + k) + d)) (hi : 3 ≤ i.val) : bottomBits a i = 0 := by
  revert hi
  refine Fin.addCases (fun i => ?_) (fun i _ => ?_) i
  · refine Fin.addCases (fun j h => ?_) (fun j _ => ?_) i
    · exact False.elim (not_le_of_gt j.isLt h)
    · simp [bottomBits, lowerBits]
  · simp [bottomBits, lowerBits]

private theorem centralBit_supported {d k : ℕ} (a : ZMod 2)
    (i : Fin ((3 + k) + d)) (hi : 1 ≤ i.val) : centralBit a i = 0 := by
  revert hi
  refine Fin.addCases (fun i => ?_) (fun i _ => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j _ => ?_) i
    · refine Fin.cases (fun h => ?_) (fun b _ => ?_) j
      · exact False.elim ((by decide : ¬ 1 ≤ (0 : ℕ)) h)
      · simp [centralBit, bottomBits, lowerBits]
    · simp [centralBit, bottomBits, lowerBits]
  · simp [centralBit, bottomBits, lowerBits]

private def squareWord {d k : ℕ} (c : NoncentralEightRelatorData d k) :
    Fin ((3 + k) + d) → Fin ((3 + k) + d) → ZMod 2 :=
  Fin.addCases (Fin.addCases (Fin.cases 0 (fun i => centralBit (c.baseSquare i)))
    (fun j => bottomBits (c.lowerSquare j)))
    fun i => lowerBits (c.coeff ⟨(i, i), le_rfl⟩)

private def commuteWord {d k : ℕ} (c : NoncentralEightRelatorData d k) :
    Fin ((3 + k) + d) → Fin ((3 + k) + d) → Fin ((3 + k) + d) → ZMod 2 :=
  Fin.addCases (Fin.addCases (fun _ _ => 0)
    (fun i => Fin.addCases (Fin.addCases (fun _ => 0) (fun j =>
      if h : j < i then centralBit (c.lowerComm ⟨⟨(j, i), h.le⟩, h⟩) else 0)) (fun _ => 0)))
    fun i => Fin.addCases (Fin.addCases (Fin.cases 0 (fun j => centralBit (c.baseAction i j)))
      (fun j => bottomBits (c.action i j)))
      fun j => if h : j < i then lowerBits (c.coeff ⟨(j, i), h.le⟩) else 0

private def triangularWords {d k : ℕ} (c : NoncentralEightRelatorData d k) :
    TriangularWordRelators ((3 + k) + d) where
  square := squareWord c
  commute := commuteWord c
  square_support := by
    intro i j
    refine Fin.addCases (fun a => ?_) (fun a h => ?_) i
    · refine Fin.addCases (fun a => ?_) (fun a h => ?_) a
      · refine Fin.cases (fun _ => ?_) (fun a h => ?_) a
        · simp [squareWord]
        · simpa [squareWord] using centralBit_supported (c.baseSquare a) j
            (by change a.val + 1 ≤ j.val at h; omega)
      · simpa [squareWord] using bottomBits_supported (c.lowerSquare a) j
          (by change 3 + a.val ≤ j.val at h; omega)
    · simpa [squareWord] using lowerBits_supported (c.coeff ⟨(a, a), le_rfl⟩) j
        (by change 3 + k + a.val ≤ j.val at h; omega)
  commute_support := by
    intro i j l
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · refine Fin.addCases (fun a _ _ => ?_) (fun a => ?_) a
      · simp [commuteWord]
      · refine Fin.addCases (fun b => ?_) (fun b _ _ => ?_) j
        · refine Fin.addCases (fun b _ _ => ?_) (fun b _ h => ?_) b
          · simp [commuteWord]
          · have hl : 1 ≤ l.val := by change 3 + a.val ≤ l.val at h; omega
            by_cases hab : b < a
            · simpa [commuteWord, hab] using centralBit_supported (c.lowerComm ⟨⟨(b, a), hab.le⟩, hab⟩) l hl
            · simp [commuteWord, hab]
        · simp [commuteWord]
    · refine Fin.addCases (fun b => ?_) (fun b _ h => ?_) j
      · refine Fin.addCases (fun b => ?_) (fun b _ h => ?_) b
        · refine Fin.cases (fun _ _ => ?_) (fun b _ h => ?_) b
          · simp [commuteWord]
          · simpa [commuteWord] using centralBit_supported (c.baseAction a b) l
              (by change 3 + k + a.val ≤ l.val at h; omega)
        · simpa [commuteWord] using bottomBits_supported (c.action a b) l
            (by change 3 + k + a.val ≤ l.val at h; omega)
      · have hl : 3 + k ≤ l.val := by change 3 + k + a.val ≤ l.val at h; omega
        by_cases hab : b < a
        · simpa [commuteWord, hab] using lowerBits_supported (c.coeff ⟨(b, a), hab.le⟩) l hl
        · simp [commuteWord, hab]

/-- The layer chart is a triangular binary word presentation. -/
private def NoncentralEightChart.toTriangularWordChart {G : Type*} [Group G] {d k : ℕ}
    {c : NoncentralEightRelatorData d k} (g : NoncentralEightChart c G) :
    TriangularWordChart (triangularWords c) G := by
  let v := centralThirdLayerGenerators g.z g.y g.x
  have hLower (p : CentralThirdLayerCoordinate k 3) :
      bitWord v (lowerBits p) = centralThirdLayerWord g.z g.y p := by
    unfold v lowerBits centralThirdLayerGenerators centralThirdLayerWord
    rw [bitWord_append, bitWord_append, bitWord_zero, one_mul]
  have hBottom (p : Fin 3 → ZMod 2) : bitWord v (bottomBits p) = bitWord g.z p := by
    unfold bottomBits
    rw [hLower, centralThirdLayerWord, bitWord_zero, one_mul]
  have hCentral (a : ZMod 2) : bitWord v (centralBit a) = g.z 0 ^ a.val := by
    rw [centralBit, hBottom]
    change bitWord (g.z ∘ Fin.succ) (0 : Fin 2 → ZMod 2) * g.z 0 ^ a.val = _
    rw [bitWord_zero, one_mul]
  simp only [v, centralThirdLayerGenerators] at hLower hBottom hCentral
  refine ⟨v, g.generators, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · refine Fin.cases ?_ (fun a => ?_) a
        · simpa [v, centralThirdLayerGenerators, triangularWords, squareWord] using g.z0_square
        · simpa [v, centralThirdLayerGenerators, triangularWords, squareWord, hCentral] using g.third_square a
      · simpa [v, centralThirdLayerGenerators, triangularWords, squareWord, hBottom] using g.lower_square a
    · simpa [v, centralThirdLayerGenerators, triangularWords, squareWord, hLower] using g.upper_square a
  · intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · refine Fin.addCases (fun b => ?_) (fun b h => ?_) j
        · refine Fin.addCases (fun b _ => ?_) (fun b h => ?_) b
          · simpa [v, centralThirdLayerGenerators, triangularWords, commuteWord]
              using (g.third_commute a b).commutator_eq
          · have ha := a.isLt
            change 3 + b.val < a.val at h
            omega
        · have ha := a.isLt
          change 3 + k + b.val < a.val at h
          omega
      · refine Fin.addCases (fun b => ?_) (fun b h => ?_) j
        · refine Fin.addCases (fun b _ => ?_) (fun b h => ?_) b
          · simpa [v, centralThirdLayerGenerators, triangularWords, commuteWord]
              using (g.lower_third_commute a b).commutator_eq
          · change 3 + b.val < 3 + a.val at h
            have hab : b < a := by omega
            simpa [v, centralThirdLayerGenerators, triangularWords, commuteWord, hab, hCentral]
              using g.lower_comm ⟨⟨(b, a), hab.le⟩, hab⟩
        · have ha := a.isLt
          change 3 + k + b.val < 3 + a.val at h
          omega
    · refine Fin.addCases (fun b => ?_) (fun b h => ?_) j
      · refine Fin.addCases (fun b => ?_) (fun b _ => ?_) b
        · refine Fin.cases (fun _ => ?_) (fun b _ => ?_) b
          · have h : Commute (g.x a) (g.z 0) := mem_center_iff.mp g.central_z0 (g.x a)
            simpa [v, centralThirdLayerGenerators, triangularWords, commuteWord] using h.commutator_eq
          · simpa [v, centralThirdLayerGenerators, triangularWords, commuteWord, hCentral] using g.base_action_eq a b
        · simpa [v, centralThirdLayerGenerators, triangularWords, commuteWord, hBottom] using g.action_eq a b
      · change 3 + k + b.val < 3 + k + a.val at h
        have hab : b < a := by omega
        simpa [v, centralThirdLayerGenerators, triangularWords, commuteWord, hab, hLower]
          using g.upper_comm ⟨(b, a), hab.le⟩ hab

/-- Admissible relator codes bound the number of noncentral order-eight
third-layer charts at fixed upper and lower dimensions. -/
theorem gWith_noncentralEightChart_le {d k : ℕ} (C : NoncentralEightRelatorData d k → Prop)
    [Finite {c // C c}] :
    gWith (fun G => ∃ c, C c ∧ Nonempty (NoncentralEightChart c G)) (2 ^ ((3 + k) + d)) ≤
      Nat.card {c // C c} := by
  apply gWith_le_nat_card_of_triangularWordChart (fun c : {c // C c} => triangularWords c.val)
  rintro G _ ⟨c, hc, ⟨g⟩⟩
  exact ⟨⟨c, hc⟩, ⟨g.toTriangularWordChart⟩⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralEightChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralEightChart_le

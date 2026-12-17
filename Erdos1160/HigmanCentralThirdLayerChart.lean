module

public import Erdos1160.HigmanTriangularPresentation
public import Erdos1160.HigmanWord
public import Erdos1160.Classes

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

variable {G H : Type*} [Group G] [Group H]

/-- A word in the second layer is determined by its second- and third-layer bits. -/
abbrev CentralThirdLayerCoordinate (k t : ℕ) := (Fin k → ZMod 2) × (Fin t → ZMod 2)

/-- The generating tuple places the central layer first, then the other two layers. -/
def centralThirdLayerGenerators {d k t : ℕ} (z : Fin t → G) (y : Fin k → G) (x : Fin d → G) :
    Fin ((t + k) + d) → G :=
  Fin.append (Fin.append z y) x

/-- Evaluate the ordered word representing an element of the second layer. -/
def centralThirdLayerWord {k t : ℕ} (z : Fin t → G) (y : Fin k → G)
    (w : CentralThirdLayerCoordinate k t) : G :=
  bitWord y w.1 * bitWord z w.2

/-- Relative squares and commutators with a central elementary third layer. -/
structure CentralThirdLayerRelatorData (d k t : ℕ) where
  coeff : Idx d → CentralThirdLayerCoordinate k t
  lowerSquare : Fin k → Fin t → ZMod 2
  action : Fin d → Fin k → Fin t → ZMod 2

/-- A chart for an elementary central third layer and an abelian second layer. -/
structure CentralThirdLayerChart {d k t : ℕ} (c : CentralThirdLayerRelatorData d k t)
    (G : Type*) [Group G] where
  z : Fin t → G
  y : Fin k → G
  x : Fin d → G
  central_z : ∀ i, z i ∈ center G
  z_square : ∀ i, z i ^ 2 = 1
  lower_comm : ∀ i j, Commute (y i) (y j)
  lower_square : ∀ j, y j ^ 2 = bitWord z (c.lowerSquare j)
  action_eq : ∀ i j, ⁅x i, y j⁆ = bitWord z (c.action i j)
  upper_square : ∀ i, x i ^ 2 = centralThirdLayerWord z y (c.coeff ⟨(i, i), le_rfl⟩)
  upper_comm : ∀ p : Idx d, p.val.1 < p.val.2 →
    ⁅x p.val.1, x p.val.2⁆ = centralThirdLayerWord z y (c.coeff p)
  generators : closure (Set.range (centralThirdLayerGenerators z y x)) = ⊤

private theorem bitWord_mem {d : ℕ} (S : Subgroup G) (x : Fin d → G) (h : ∀ i, x i ∈ S)
    (w : Fin d → ZMod 2) : bitWord x w ∈ S := by
  induction d with
  | zero => exact S.one_mem
  | succ d ih =>
    rw [bitWord]
    exact S.mul_mem (ih _ (fun i => h i.succ) _) (S.pow_mem (h 0) _)

private theorem bitWord_pair {d : ℕ} (x : Fin d → G) (y : Fin d → H) (w : Fin d → ZMod 2) :
    bitWord (fun i => (x i, y i)) w = (bitWord x w, bitWord y w) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [bitWord, bitWord, bitWord]
    change bitWord (fun i => (x i.succ, y i.succ)) (Fin.tail w) * (x 0, y 0) ^ (w 0).val = _
    rw [ih]
    rfl

private theorem central_pair {z : G} {w : H} (hz : z ∈ center G) (hw : w ∈ center H) (g : G × H) :
    Commute g (z, w) :=
  Prod.ext (mem_center_iff.mp hz g.1) (mem_center_iff.mp hw g.2)

set_option maxHeartbeats 400000 in
/-- At the binary collection bound, equal charts determine isomorphic groups. -/
theorem CentralThirdLayerChart.mulEquiv [Finite G] [Finite H] {d k t : ℕ}
    {c : CentralThirdLayerRelatorData d k t}
    (g : CentralThirdLayerChart c G) (h : CentralThirdLayerChart c H)
    (hG : Nat.card G = 2 ^ ((t + k) + d)) (hH : Nat.card H = 2 ^ ((t + k) + d)) :
    Nonempty (G ≃* H) := by
  let a := centralThirdLayerGenerators g.z g.y g.x
  let b := centralThirdLayerGenerators h.z h.y h.x
  let z (i : Fin t) := (g.z i, h.z i)
  let y (i : Fin k) := (g.y i, h.y i)
  let x (i : Fin d) := (g.x i, h.x i)
  let v := centralThirdLayerGenerators z y x
  have hv (i : Fin ((t + k) + d)) : (a i, b i) = v i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp [a, b, v, centralThirdLayerGenerators, z, y]
    · simp [a, b, v, centralThirdLayerGenerators, x]
  have hvz (i : Fin t) : v ((i.castAdd k).castAdd d) = z i := by
    simp [v, centralThirdLayerGenerators]
  have hvy (i : Fin k) : v ((i.natAdd t).castAdd d) = y i := by
    simp [v, centralThirdLayerGenerators]
  have hvx (i : Fin d) : v (i.natAdd (t + k)) = x i := by
    simp [v, centralThirdLayerGenerators]
  have hzword (u : Fin t → ZMod 2) (m : ℕ) (hm : t ≤ m) :
      bitWord z u ∈ generatorPrefix v m := by
    apply bitWord_mem
    intro i
    rw [← hvz]
    exact mem_generatorPrefix v _ (i.isLt.trans_le hm)
  have hyword (u : CentralThirdLayerCoordinate k t) (m : ℕ) (hm : t + k ≤ m) :
      centralThirdLayerWord z y u ∈ generatorPrefix v m := by
    apply (generatorPrefix v m).mul_mem
    · apply bitWord_mem
      intro i
      rw [← hvy]
      exact mem_generatorPrefix v _ ((Nat.add_lt_add_left i.isLt t).trans_le hm)
    · exact hzword _ _ (Nat.le_add_right t k |>.trans hm)
  have hcenter (i : Fin t) (u : G × H) : Commute u (z i) :=
    central_pair (g.central_z i) (h.central_z i) u
  refine mulEquiv_of_triangular_pair a b g.generators h.generators hG hH ?_ ?_
  · simpa only [hv] using (show ∀ i, v i ^ 2 ∈ generatorPrefix v i.val from by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [hvz, show z i ^ 2 = 1 from Prod.ext (g.z_square i) (h.z_square i)]
          exact (generatorPrefix v _).one_mem
        · rw [hvy, show y i ^ 2 = bitWord z (c.lowerSquare i) by
            rw [bitWord_pair]
            exact Prod.ext (g.lower_square i) (h.lower_square i)]
          exact hzword _ _ (Nat.le_add_right t i.val)
      · rw [hvx, show x i ^ 2 = centralThirdLayerWord z y (c.coeff ⟨(i, i), le_rfl⟩) by
          unfold centralThirdLayerWord
          rw [bitWord_pair, bitWord_pair]
          exact Prod.ext (g.upper_square i) (h.upper_square i)]
        exact hyword _ _ (Nat.le_add_right (t + k) i.val))
  · simpa only [hv] using (show ∀ i j, j < i → ⁅v i, v j⁆ ∈ generatorPrefix v i.val from by
      intro i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · intro _
          rw [hvz, (hcenter i _).symm.commutator_eq]
          exact (generatorPrefix v _).one_mem
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
            · intro _
              rw [hvy, hvz, (hcenter j _).commutator_eq]
              exact (generatorPrefix v _).one_mem
            · intro _
              rw [hvy, hvy]
              have hc : Commute (y i) (y j) :=
                Prod.ext (g.lower_comm i j).eq (h.lower_comm i j).eq
              rw [hc.commutator_eq]
              exact (generatorPrefix v _).one_mem
          · intro hlt
            have hc : t + k + j.val < t + i.val := hlt
            have hi := i.isLt
            omega
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · intro _
            rw [hvx, hvz, (hcenter j _).commutator_eq]
            exact (generatorPrefix v _).one_mem
          · intro _
            rw [hvx, hvy, show ⁅x i, y j⁆ = bitWord z (c.action i j) by
              rw [bitWord_pair]
              exact Prod.ext (g.action_eq i j) (h.action_eq i j)]
            exact hzword _ _ (by change t ≤ t + k + i.val; omega)
        · intro hlt
          have hval : t + k + j.val < t + k + i.val := hlt
          have hji : j < i := show j.val < i.val by omega
          let p : Idx d := ⟨(j, i), hji.le⟩
          have he : ⁅x j, x i⁆ = centralThirdLayerWord z y (c.coeff p) := by
            unfold centralThirdLayerWord
            rw [bitWord_pair, bitWord_pair]
            exact Prod.ext (g.upper_comm p hji) (h.upper_comm p hji)
          rw [hvx, hvx, ← commutatorElement_inv, he]
          exact (generatorPrefix v _).inv_mem (hyword _ _ (Nat.le_add_right (t + k) i.val)))

instance (d k t : ℕ) : Finite (CentralThirdLayerRelatorData d k t) :=
  Finite.of_injective (fun c : CentralThirdLayerRelatorData d k t => (c.coeff, c.lowerSquare, c.action))
    (by
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ heq
      obtain ⟨ha, hbc⟩ := Prod.ext_iff.mp heq
      obtain ⟨hb, hc⟩ := Prod.ext_iff.mp hbc
      cases ha
      cases hb
      cases hc
      rfl)

/-- Admissible relator data bound the number of group classes they chart. -/
theorem gWith_centralThirdLayerChart_le {d k t : ℕ} (C : CentralThirdLayerRelatorData d k t → Prop) :
    gWith (fun G => ∃ c, C c ∧ Nonempty (CentralThirdLayerChart c G)) (2 ^ ((t + k) + d)) ≤
      Nat.card {c // C c} := by
  classical
  let P (G : FiniteGrp.{0}) := ∃ c, C c ∧ Nonempty (CentralThirdLayerChart c G)
  let X := classesWith P (2 ^ ((t + k) + d))
  have hrep (x : X) : ∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ ((t + k) + d) ∧
      P G ∧ cls G = x.val := by
    obtain ⟨G, ⟨hG, hP⟩, he⟩ := x.property
    exact ⟨G, hG, hP, he⟩
  choose G hG hP he using hrep
  choose c hc hchart using hP
  let code (x : X) : {c // C c} := ⟨c x, hc x⟩
  have hinj : Function.Injective code := by
    intro x y hxy
    have hdata : c x = c y := congrArg Subtype.val hxy
    obtain ⟨chartX⟩ := hchart x
    obtain ⟨chartY⟩ := hchart y
    have hY : CentralThirdLayerChart (c x) (G y) := hdata.symm ▸ chartY
    have hi := CentralThirdLayerChart.mulEquiv chartX hY (hG x) (hG y)
    apply Subtype.ext
    exact (he x).symm.trans (((cls_eq_iff _ _).2 hi).trans (he y))
  exact Nat.card_le_card_of_injective code hinj

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerChart_le

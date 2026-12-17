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

/-- A third-layer coordinate consists of a second-layer word and one central bit. -/
abbrev ThirdLayerCoordinate (k : ℕ) := (Fin k → ZMod 2) × ZMod 2

/-- The single central generator is followed by the second and first layer generators. -/
def thirdLayerGenerators {d k : ℕ} (z : G) (y : Fin k → G) (x : Fin d → G) :
    Fin ((k + 1) + d) → G := Fin.append (Fin.cons z y) x

/-- Evaluate a coordinate for the abelian second layer. -/
def thirdLayerWord {k : ℕ} (z : G) (y : Fin k → G) (w : ThirdLayerCoordinate k) : G :=
  bitWord y w.1 * z ^ w.2.val

/-- The relative squares and commutators of marked lifts in a three-layer binary group. -/
structure ThirdLayerRelatorData (d k : ℕ) where
  coeff : Idx d → ThirdLayerCoordinate k
  lowerSquare : Fin k → ZMod 2
  action : Fin d → Fin k → ZMod 2

/-- An expansion chart with central third layer and abelian second layer. -/
structure ThirdLayerChart {d k : ℕ} (c : ThirdLayerRelatorData d k) (G : Type*) [Group G] where
  z : G
  y : Fin k → G
  x : Fin d → G
  central_z : z ∈ center G
  z_square : z ^ 2 = 1
  lower_comm : ∀ i j, Commute (y i) (y j)
  lower_square : ∀ j, y j ^ 2 = z ^ (c.lowerSquare j).val
  action_eq : ∀ i j, ⁅x i, y j⁆ = z ^ (c.action i j).val
  upper_square : ∀ i, x i ^ 2 = thirdLayerWord z y (c.coeff ⟨(i, i), le_rfl⟩)
  upper_comm : ∀ p : Idx d, p.1.1 < p.1.2 →
    ⁅x p.1.1, x p.1.2⁆ = thirdLayerWord z y (c.coeff p)
  generators : closure (Set.range (thirdLayerGenerators z y x)) = ⊤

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

private theorem thirdLayerWord_pair_mem {d k : ℕ}
    (z : G × H) (y : Fin k → G × H) (x : Fin d → G × H) (w : ThirdLayerCoordinate k) (i : ℕ)
    (hi : k + 1 ≤ i) : thirdLayerWord z y w ∈ generatorPrefix (thirdLayerGenerators z y x) i := by
  let S := generatorPrefix (thirdLayerGenerators z y x) i
  have hz : z ∈ S := by
    have h := mem_generatorPrefix (thirdLayerGenerators z y x) ((0 : Fin (k + 1)).castAdd d)
      (show (0 : ℕ) < i by omega)
    simpa [S, thirdLayerGenerators] using h
  have hy (j : Fin k) : y j ∈ S := by
    have hj := j.isLt
    have h := mem_generatorPrefix (thirdLayerGenerators z y x) (j.succ.castAdd d)
      (show j.val + 1 < i by omega)
    simpa [S, thirdLayerGenerators] using h
  exact S.mul_mem (bitWord_mem S y hy w.1) (S.pow_mem hz _)

private theorem central_pair {z : G} {w : H} (hz : z ∈ center G) (hw : w ∈ center H) (g : G × H) :
    Commute g (z, w) := by
  exact Prod.ext (mem_center_iff.mp hz g.1) (mem_center_iff.mp hw g.2)

/-- At the binary collection bound, equal three-layer relator data determine the group. -/
theorem ThirdLayerChart.mulEquiv [Finite G] [Finite H] {d k : ℕ} {c : ThirdLayerRelatorData d k}
    (g : ThirdLayerChart c G) (h : ThirdLayerChart c H)
    (hG : Nat.card G = 2 ^ ((k + 1) + d)) (hH : Nat.card H = 2 ^ ((k + 1) + d)) :
    Nonempty (G ≃* H) := by
  let a := thirdLayerGenerators g.z g.y g.x
  let b := thirdLayerGenerators h.z h.y h.x
  let z := (g.z, h.z)
  let y (j : Fin k) := (g.y j, h.y j)
  let x (j : Fin d) := (g.x j, h.x j)
  let v := thirdLayerGenerators z y x
  have hv (j : Fin ((k + 1) + d)) : (a j, b j) = v j := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.cases ?_ (fun i => ?_) j <;> simp [a, b, v, thirdLayerGenerators, z, y]
    · simp [a, b, v, thirdLayerGenerators, x]
  have hv₀ : v ((0 : Fin (k + 1)).castAdd d) = z := by simp [v, thirdLayerGenerators]
  have hvl (j : Fin k) : v (j.succ.castAdd d) = y j := by simp [v, thirdLayerGenerators]
  have hvr (j : Fin d) : v (j.natAdd (k + 1)) = x j := by simp [v, thirdLayerGenerators]
  have hz (m : ℕ) (hm : 0 < m) : z ∈ generatorPrefix v m := by
    have ht := mem_generatorPrefix v ((0 : Fin (k + 1)).castAdd d) hm
    simpa [v, thirdLayerGenerators] using ht
  have lower_sq (j : Fin k) : y j ^ 2 = z ^ (c.lowerSquare j).val :=
    Prod.ext (g.lower_square j) (h.lower_square j)
  have upper_sq (j : Fin d) : x j ^ 2 = thirdLayerWord z y (c.coeff ⟨(j, j), le_rfl⟩) := by
    unfold thirdLayerWord
    rw [bitWord_pair]
    exact Prod.ext (g.upper_square j) (h.upper_square j)
  refine mulEquiv_of_triangular_pair a b g.generators h.generators hG hH ?_ ?_
  · simpa only [hv] using (show ∀ j, v j ^ 2 ∈ generatorPrefix v j.val from by
      intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.cases ?_ (fun i => ?_) j
        · rw [hv₀]
          change z ^ 2 ∈ generatorPrefix v 0
          rw [show z ^ 2 = 1 from Prod.ext g.z_square h.z_square]
          exact (generatorPrefix v 0).one_mem
        · rw [hvl]
          change y i ^ 2 ∈ generatorPrefix v (i.val + 1)
          rw [lower_sq]
          exact (generatorPrefix v (i.val + 1)).pow_mem (hz _ (by omega)) _
      · rw [hvr]
        change x j ^ 2 ∈ generatorPrefix v ((k + 1) + j.val)
        rw [upper_sq]
        exact thirdLayerWord_pair_mem z y x _ _ (Nat.le_add_right _ _))
  · simpa only [hv] using (show ∀ i j, j < i → ⁅v i, v j⁆ ∈ generatorPrefix v i.val from by
      intro i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.cases ?_ (fun l => ?_) i
        · intro hlt
          have : j.val < 0 := hlt
          exact (Nat.not_lt_zero _ this).elim
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · refine Fin.cases ?_ (fun j => ?_) j
            · intro _
              rw [hvl, hv₀]
              change ⁅y l, z⁆ ∈ generatorPrefix v (l.val + 1)
              rw [(central_pair g.central_z h.central_z (y l)).commutator_eq]
              exact (generatorPrefix v (l.val + 1)).one_mem
            · intro _
              rw [hvl, hvl]
              change ⁅y l, y j⁆ ∈ generatorPrefix v (l.val + 1)
              have hc : Commute (y l) (y j) :=
                Prod.ext (g.lower_comm l j).eq (h.lower_comm l j).eq
              rw [hc.commutator_eq]
              exact (generatorPrefix v (l.val + 1)).one_mem
          · intro hlt
            have hval : (k + 1) + j.val < l.val + 1 := hlt
            have hl := l.isLt
            omega
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · refine Fin.cases ?_ (fun j => ?_) j
          · intro _
            rw [hvr, hv₀]
            change ⁅x i, z⁆ ∈ generatorPrefix v ((k + 1) + i.val)
            rw [(central_pair g.central_z h.central_z (x i)).commutator_eq]
            exact (generatorPrefix v ((k + 1) + i.val)).one_mem
          · intro _
            rw [hvr, hvl]
            change ⁅x i, y j⁆ ∈ generatorPrefix v ((k + 1) + i.val)
            rw [show ⁅x i, y j⁆ = z ^ (c.action i j).val from
              Prod.ext (g.action_eq i j) (h.action_eq i j)]
            exact (generatorPrefix v ((k + 1) + i.val)).pow_mem (hz _ (by omega)) _
        · intro hlt
          have hval : (k + 1) + j.val < (k + 1) + i.val := hlt
          have hji : j < i := show j.val < i.val by omega
          let p : Idx d := ⟨(j, i), hji.le⟩
          have he : ⁅x j, x i⁆ = thirdLayerWord z y (c.coeff p) := by
            unfold thirdLayerWord
            rw [bitWord_pair]
            exact Prod.ext (g.upper_comm p hji) (h.upper_comm p hji)
          rw [hvr, hvr]
          change ⁅x i, x j⁆ ∈ generatorPrefix v ((k + 1) + i.val)
          rw [← commutatorElement_inv, he]
          exact (generatorPrefix v _).inv_mem (thirdLayerWord_pair_mem z y x _ _ (by omega)))

/-- Any family of admissible relator data bounds the count of groups it charts. -/
theorem gWith_thirdLayerChart_le {d k : ℕ} (C : ThirdLayerRelatorData d k → Prop) :
    gWith (fun G => ∃ c, C c ∧ Nonempty (ThirdLayerChart c G)) (2 ^ ((k + 1) + d)) ≤
      Nat.card {c // C c} := by
  classical
  let P (G : FiniteGrp.{0}) := ∃ c, C c ∧ Nonempty (ThirdLayerChart c G)
  let X := classesWith P (2 ^ ((k + 1) + d))
  have hrep (x : X) : ∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ ((k + 1) + d) ∧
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
    have hY : ThirdLayerChart (c x) (G y) := hdata.symm ▸ chartY
    have hi := ThirdLayerChart.mulEquiv chartX hY (hG x) (hG y)
    apply Subtype.ext
    exact (he x).symm.trans (((cls_eq_iff _ _).2 hi).trans (he y))
  let : Finite (ThirdLayerRelatorData d k) :=
    Finite.of_injective (fun c : ThirdLayerRelatorData d k => (c.coeff, c.lowerSquare, c.action))
      (by
        rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ heq
        obtain ⟨ha, hbc⟩ := Prod.ext_iff.mp heq
        obtain ⟨hb, hc'⟩ := Prod.ext_iff.mp hbc
        cases ha
        cases hb
        cases hc'
        rfl)
  exact Nat.card_le_card_of_injective code hinj

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.ThirdLayerChart.mulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.ThirdLayerChart.mulEquiv

/-- info: 'Erdos1160.Higman.gWith_thirdLayerChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_thirdLayerChart_le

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

/-- The second-layer bits and a coordinate in the cyclic third layer. -/
abbrev CyclicThirdLayerCoordinate (k : ℕ) := (Fin k → ZMod 2) × ZMod 4

/-- The generating tuple starts with the square of the central generator,
then the central generator, followed by the second and first layers. -/
def cyclicThirdLayerGenerators {d k : ℕ} (z : G) (y : Fin k → G) (x : Fin d → G) :
    Fin ((2 + k) + d) → G :=
  Fin.append (Fin.append (fun i : Fin 2 => if i = 0 then z ^ 2 else z) y) x

@[simp]
theorem cyclicThirdLayerGenerators_central {d k : ℕ} (z : G) (y : Fin k → G) (x : Fin d → G)
    (i : Fin 2) :
    cyclicThirdLayerGenerators z y x ((i.castAdd k).castAdd d) = if i = 0 then z ^ 2 else z := by
  simp [cyclicThirdLayerGenerators]

@[simp]
theorem cyclicThirdLayerGenerators_lower {d k : ℕ} (z : G) (y : Fin k → G) (x : Fin d → G)
    (j : Fin k) :
    cyclicThirdLayerGenerators z y x ((j.natAdd 2).castAdd d) = y j := by
  simp [cyclicThirdLayerGenerators]

@[simp]
theorem cyclicThirdLayerGenerators_upper {d k : ℕ} (z : G) (y : Fin k → G) (x : Fin d → G)
    (i : Fin d) : cyclicThirdLayerGenerators z y x (i.natAdd (2 + k)) = x i := by
  simp [cyclicThirdLayerGenerators]

/-- Evaluate the ordered word representing an element of the second layer. -/
def cyclicThirdLayerWord {k : ℕ} (z : G) (y : Fin k → G) (w : CyclicThirdLayerCoordinate k) : G :=
  bitWord y w.1 * z ^ w.2.val

/-- Relative square and commutator data with a cyclic third layer. -/
structure CyclicThirdLayerRelatorData (d k : ℕ) where
  coeff : Idx d → CyclicThirdLayerCoordinate k
  lowerSquare : Fin k → ZMod 4
  action : Fin d → Fin k → ZMod 2

/-- A chart with a central cyclic third layer and an abelian second layer. -/
structure CyclicThirdLayerChart {d k : ℕ} (c : CyclicThirdLayerRelatorData d k)
    (G : Type*) [Group G] where
  z : G
  y : Fin k → G
  x : Fin d → G
  central_z : z ∈ center G
  z_fourth : z ^ 4 = 1
  lower_comm : ∀ i j, Commute (y i) (y j)
  lower_square : ∀ j, y j ^ 2 = z ^ (c.lowerSquare j).val
  action_eq : ∀ i j, ⁅x i, y j⁆ = z ^ (2 * (c.action i j).val)
  upper_square : ∀ i, x i ^ 2 = cyclicThirdLayerWord z y (c.coeff ⟨(i, i), le_rfl⟩)
  upper_comm : ∀ p : Idx d, p.val.1 < p.val.2 →
    ⁅x p.val.1, x p.val.2⁆ = cyclicThirdLayerWord z y (c.coeff p)
  generators : closure (Set.range (cyclicThirdLayerGenerators z y x)) = ⊤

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
/-- At the binary collection bound, equal cyclic third-layer charts determine isomorphic groups. -/
theorem CyclicThirdLayerChart.mulEquiv [Finite G] [Finite H] {d k : ℕ}
    {c : CyclicThirdLayerRelatorData d k}
    (g : CyclicThirdLayerChart c G) (h : CyclicThirdLayerChart c H)
    (hG : Nat.card G = 2 ^ ((2 + k) + d)) (hH : Nat.card H = 2 ^ ((2 + k) + d)) :
    Nonempty (G ≃* H) := by
  let a := cyclicThirdLayerGenerators g.z g.y g.x
  let b := cyclicThirdLayerGenerators h.z h.y h.x
  let z := (g.z, h.z)
  let y (i : Fin k) := (g.y i, h.y i)
  let x (i : Fin d) := (g.x i, h.x i)
  let v := cyclicThirdLayerGenerators z y x
  have hv (i : Fin ((2 + k) + d)) : (a i, b i) = v i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · by_cases hi : i = 0 <;> simp [a, b, v, z, hi]
      · simp [a, b, v, y]
    · simp [a, b, v, x]
  have hvz (i : Fin 2) : v ((i.castAdd k).castAdd d) = if i = 0 then z ^ 2 else z := by
    simp [v]
  have hvz0 : v (((0 : Fin 2).castAdd k).castAdd d) = z ^ 2 := by
    simp [v]
  have hvz1 : v (((1 : Fin 2).castAdd k).castAdd d) = z := by
    simp [v]
  have hvy (j : Fin k) : v ((j.natAdd 2).castAdd d) = y j := by
    simp [v]
  have hvx (i : Fin d) : v (i.natAdd (2 + k)) = x i := by
    simp [v]
  have hzpow (n m : ℕ) (hm : 2 ≤ m) : z ^ n ∈ generatorPrefix v m := by
    apply (generatorPrefix v m).pow_mem
    rw [← hvz1]
    exact mem_generatorPrefix v _ (by change 1 < m; omega)
  have hyword (u : CyclicThirdLayerCoordinate k) (m : ℕ) (hm : 2 + k ≤ m) :
      cyclicThirdLayerWord z y u ∈ generatorPrefix v m := by
    apply (generatorPrefix v m).mul_mem
    · apply bitWord_mem
      intro j
      rw [← hvy]
      exact mem_generatorPrefix v _ ((Nat.add_lt_add_left j.isLt 2).trans_le hm)
    · exact hzpow _ _ (Nat.le_add_right 2 k |>.trans hm)
  have hcenter (i : Fin 2) (u : G × H) : Commute u (if i = 0 then z ^ 2 else z) := by
    have hc := central_pair g.central_z h.central_z u
    split
    · exact hc.pow_right 2
    · exact hc
  have hzfourth : z ^ 4 = 1 := Prod.ext g.z_fourth h.z_fourth
  have hlow (j : Fin k) : y j ^ 2 = z ^ (c.lowerSquare j).val :=
    Prod.ext (g.lower_square j) (h.lower_square j)
  have haction (i : Fin d) (j : Fin k) : ⁅x i, y j⁆ = z ^ (2 * (c.action i j).val) :=
    Prod.ext (g.action_eq i j) (h.action_eq i j)
  have hsquare (i : Fin d) : x i ^ 2 =
      cyclicThirdLayerWord z y (c.coeff ⟨(i, i), le_rfl⟩) := by
    unfold cyclicThirdLayerWord
    rw [bitWord_pair]
    exact Prod.ext (g.upper_square i) (h.upper_square i)
  have hupper (p : Idx d) (hp : p.val.1 < p.val.2) :
      ⁅x p.val.1, x p.val.2⁆ = cyclicThirdLayerWord z y (c.coeff p) := by
    unfold cyclicThirdLayerWord
    rw [bitWord_pair]
    exact Prod.ext (g.upper_comm p hp) (h.upper_comm p hp)
  refine mulEquiv_of_triangular_pair a b g.generators h.generators hG hH ?_ ?_
  · simpa only [hv] using (show ∀ i, v i ^ 2 ∈ generatorPrefix v i.val from by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · by_cases hi : i = 0
          · rw [hvz, ite_eq_left hi, ← pow_mul, hzfourth]
            exact (generatorPrefix v _).one_mem
          · rw [hvz, ite_eq_right hi, ← hvz0]
            apply mem_generatorPrefix
            have hi' : i.val ≠ 0 := fun he => hi (Fin.ext he)
            show 0 < i.val
            omega
        · rw [hvy, hlow]
          exact hzpow _ _ (Nat.le_add_right 2 j.val)
      · rw [hvx, hsquare]
        exact hyword _ _ (Nat.le_add_right (2 + k) i.val))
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
            have hc : 2 + k + j.val < 2 + i.val := hlt
            have hi := i.isLt
            omega
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · intro _
            rw [hvx, hvz, (hcenter j _).commutator_eq]
            exact (generatorPrefix v _).one_mem
          · intro _
            rw [hvx, hvy, haction]
            exact hzpow _ _ (by change 2 ≤ 2 + k + i.val; omega)
        · intro hlt
          have hval : 2 + k + j.val < 2 + k + i.val := hlt
          have hji : j < i := show j.val < i.val by omega
          let p : Idx d := ⟨(j, i), hji.le⟩
          have he : ⁅x j, x i⁆ = cyclicThirdLayerWord z y (c.coeff p) := hupper p hji
          rw [hvx, hvx, ← commutatorElement_inv, he]
          exact (generatorPrefix v _).inv_mem (hyword _ _ (Nat.le_add_right (2 + k) i.val)))

instance (d k : ℕ) : Finite (CyclicThirdLayerRelatorData d k) :=
  Finite.of_injective (fun c : CyclicThirdLayerRelatorData d k => (c.coeff, c.lowerSquare, c.action))
    (by
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ heq
      obtain ⟨ha, hbc⟩ := Prod.ext_iff.mp heq
      obtain ⟨hb, hc⟩ := Prod.ext_iff.mp hbc
      cases ha
      cases hb
      cases hc
      rfl)

/-- Admissible relator data bound the number of group classes they chart. -/
theorem gWith_cyclicThirdLayerChart_le {d k : ℕ} (C : CyclicThirdLayerRelatorData d k → Prop) :
    gWith (fun G => ∃ c, C c ∧ Nonempty (CyclicThirdLayerChart c G)) (2 ^ ((2 + k) + d)) ≤
      Nat.card {c // C c} := by
  classical
  let P (G : FiniteGrp.{0}) := ∃ c, C c ∧ Nonempty (CyclicThirdLayerChart c G)
  let X := classesWith P (2 ^ ((2 + k) + d))
  have hrep (x : X) : ∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ ((2 + k) + d) ∧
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
    have hY : CyclicThirdLayerChart (c x) (G y) := hdata.symm ▸ chartY
    have hi := CyclicThirdLayerChart.mulEquiv chartX hY (hG x) (hG y)
    apply Subtype.ext
    exact (he x).symm.trans (((cls_eq_iff _ _).2 hi).trans (he y))
  exact Nat.card_le_card_of_injective code hinj

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_cyclicThirdLayerChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_cyclicThirdLayerChart_le

/-- info: 'Erdos1160.Higman.CyclicThirdLayerChart.mulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.CyclicThirdLayerChart.mulEquiv

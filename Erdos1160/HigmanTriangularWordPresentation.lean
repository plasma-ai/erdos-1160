module

public import Erdos1160.HigmanTriangularPresentation
public import Erdos1160.ThirdLayerWordLifts
public import Erdos1160.Classes

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

variable {G H : Type*} [Group G] [Group H]

private theorem bitWord_mem_of_nonzero {n : ℕ} (S : Subgroup G) (x : Fin n → G)
    (u : Fin n → ZMod 2) (h : ∀ i, u i ≠ 0 → x i ∈ S) : bitWord x u ∈ S := by
  induction n with
  | zero => exact S.one_mem
  | succ n ih =>
    rw [bitWord]
    apply S.mul_mem (ih _ _ fun i hi => h i.succ hi)
    by_cases hu : u 0 = 0
    · rw [hu, ZMod.val_zero, pow_zero]
      exact S.one_mem
    · exact S.pow_mem (h 0 hu) _

private theorem bitWord_mem_generatorPrefix {n : ℕ} (x : Fin n → G) (u : Fin n → ZMod 2)
    (m : ℕ) (h : ∀ i, m ≤ i.val → u i = 0) : bitWord x u ∈ generatorPrefix x m := by
  apply bitWord_mem_of_nonzero
  intro i hi
  exact mem_generatorPrefix x i (lt_of_not_ge fun him => hi (h i him))

private theorem bitWord_cast_eq {n m : ℕ} (h : n = m) (x : Fin m → G) (u : Fin m → ZMod 2) :
    bitWord (x ∘ Fin.cast h) (u ∘ Fin.cast h) = bitWord x u := by
  subst m
  rfl

private theorem bitWord_cons_eq {n : ℕ} (a : G) (x : Fin n → G) (b : ZMod 2) (u : Fin n → ZMod 2) :
    bitWord (Fin.cons a x) (Fin.cons b u) = bitWord x u * a ^ b.val := by
  have hx : (Fin.cons a x) ∘ Fin.succ = x := by funext i; simp
  simp only [bitWord, hx, Fin.tail_cons, Fin.cons_zero]

/-- Appending two generator blocks collects the higher-index block first. -/
theorem bitWord_append {n m : ℕ} (a : Fin n → G) (b : Fin m → G) (u : Fin n → ZMod 2) (v : Fin m → ZMod 2) :
    bitWord (Fin.append a b) (Fin.append u v) = bitWord b v * bitWord a u := by
  induction n with
  | zero =>
    rw [Fin.append_left_nil a b rfl, Fin.append_left_nil u v rfl, bitWord_cast_eq]
    simp only [bitWord, mul_one]
  | succ n ih =>
    have ha := Fin.cons_self_tail a
    have hu := Fin.cons_self_tail u
    rw [← ha, ← hu]
    rw [Fin.append_cons, Fin.append_cons, bitWord_cast_eq, bitWord_cons_eq, ih,
      bitWord_cons_eq, mul_assoc]

/-- Binary words for relative squares and commutators, each supported on
indices earlier than the generator of greater index. -/
structure TriangularWordRelators (n : ℕ) where
  square : Fin n → Fin n → ZMod 2
  commute : Fin n → Fin n → Fin n → ZMod 2
  square_support : ∀ i j, i.val ≤ j.val → square i j = 0
  commute_support : ∀ i j l, j < i → i.val ≤ l.val → commute i j l = 0

/-- Realization of a binary triangular word presentation by a generating tuple. -/
structure TriangularWordChart {n : ℕ} (c : TriangularWordRelators n) (G : Type*) [Group G] where
  x : Fin n → G
  generators : closure (Set.range x) = ⊤
  square_eq : ∀ i, x i ^ 2 = bitWord x (c.square i)
  commute_eq : ∀ i j, j < i → ⁅x i, x j⁆ = bitWord x (c.commute i j)

private theorem bitWord_pair {n : ℕ} (a : Fin n → G) (b : Fin n → H) (u : Fin n → ZMod 2) :
    bitWord (fun i => (a i, b i)) u = (bitWord a u, bitWord b u) := by
  apply Prod.ext
  · exact map_bitWord_hom (MonoidHom.fst G H) _ u
  · exact map_bitWord_hom (MonoidHom.snd G H) _ u

/-- Equal triangular word charts determine isomorphic groups at the full
binary collection bound. -/
theorem TriangularWordChart.mulEquiv [Finite G] [Finite H] {n : ℕ} {c : TriangularWordRelators n}
    (g : TriangularWordChart c G) (h : TriangularWordChart c H)
    (hG : Nat.card G = 2 ^ n) (hH : Nat.card H = 2 ^ n) : Nonempty (G ≃* H) := by
  let v (i : Fin n) := (g.x i, h.x i)
  apply mulEquiv_of_triangular_pair g.x h.x g.generators h.generators hG hH
  · intro i
    change v i ^ 2 ∈ generatorPrefix v i.val
    have he : v i ^ 2 = bitWord v (c.square i) := by
      rw [bitWord_pair]
      exact Prod.ext (g.square_eq i) (h.square_eq i)
    rw [he]
    exact bitWord_mem_generatorPrefix v _ _ (c.square_support i)
  · intro i j hj
    change ⁅v i, v j⁆ ∈ generatorPrefix v i.val
    have he : ⁅v i, v j⁆ = bitWord v (c.commute i j) := by
      rw [bitWord_pair]
      exact Prod.ext (g.commute_eq i j hj) (h.commute_eq i j hj)
    rw [he]
    exact bitWord_mem_generatorPrefix v _ _ (fun l => c.commute_support i j l hj)

/-- A finite array of triangular word codes bounds the groups which admit
one of its charts. -/
theorem gWith_le_nat_card_of_triangularWordChart {n : ℕ} {C : Type*} [Finite C]
    (c : C → TriangularWordRelators n) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ i : C, Nonempty (TriangularWordChart (c i) G)) :
    gWith P (2 ^ n) ≤ Nat.card C := by
  classical
  let S := classesWith P (2 ^ n)
  have hrep (x : S) : ∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ n ∧ P G ∧ cls G = x.val := by
    obtain ⟨G, ⟨hG, hP⟩, he⟩ := x.property
    exact ⟨G, hG, hP, he⟩
  choose G hG hP hcls using hrep
  choose code hcode using fun x => hcover (G x) (hG x) (hP x)
  have hinj : Function.Injective code := by
    intro x y hxy
    obtain ⟨tx⟩ := hcode x
    obtain ⟨ty⟩ := hcode y
    have ty' : TriangularWordChart (c (code x)) (G y) := hxy.symm ▸ ty
    have hi := TriangularWordChart.mulEquiv tx ty' (hG x) (hG y)
    exact Subtype.ext ((hcls x).symm.trans ((cls_eq_iff _ _).mpr hi |>.trans (hcls y)))
  exact Nat.card_le_card_of_injective code hinj

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_le_nat_card_of_triangularWordChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_le_nat_card_of_triangularWordChart

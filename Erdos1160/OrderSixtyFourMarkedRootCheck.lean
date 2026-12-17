module

public import Erdos1160.OrderSixtyFourRootIsoCheck
import all Erdos1160.OrderSixtyFourRootIsoCheck
import Erdos1160.OrderThirtyTwoQuotientRank
import Mathlib.Tactic.IntervalCases

/-!
# Checking marked order-sixty-four roots

A checked word for each label determines a binary character from its
generator values. Right products by those generators certify the permutations
that transport the character values to retained codes.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- A tuple of generators and one positive word for each group element. -/
structure OrderSixtyFourMarkWords (d : ℕ) where
  generators : Array (Fin 64)
  words : Array (List (Fin d))
  deriving Inhabited

namespace OrderSixtyFourMarkWords

/-- A generator's group label. -/
def generator {d : ℕ} (w : OrderSixtyFourMarkWords d) (i : Fin d) : Fin 64 :=
  w.generators[i.val]!

/-- The word for a group label. -/
def word {d : ℕ} (w : OrderSixtyFourMarkWords d) (a : Fin 64) : List (Fin d) :=
  w.words[a.val]!

/-- Evaluate a code of generator values on the stored word. -/
def value {d : ℕ} (w : OrderSixtyFourMarkWords d) (m : Fin (2 ^ d)) (a : Fin 64) : ZMod 2 :=
  ((w.word a).map fun i => BinaryPivot.bit m.val i).sum

/-- Every stored word has the indicated product in the root table. -/
def Checked {d : ℕ} (w : OrderSixtyFourMarkWords d) (c : Order128RootChart) : Prop :=
  c.IsStoredRoot ∧
    ∀ a : Fin 64, ((w.word a).map w.generator).foldr c.rootProduct 0 = a

instance {d : ℕ} (w : OrderSixtyFourMarkWords d) (c : Order128RootChart) :
    Decidable (w.Checked c) := by
  unfold Checked
  infer_instance

/-- A packed permutation preserves right products and transports one mark to another. -/
def Moves {d : ℕ} (w : OrderSixtyFourMarkWords d) (c : Order128RootChart)
    (source target : Fin (2 ^ d)) (forward inverse : ℕ) : Prop :=
  let f := Order128RootChart.rootIsoLabel forward
  let g := Order128RootChart.rootIsoLabel inverse
  (∀ a, f (g a) = a) ∧ f 0 = 0 ∧
    (∀ a i, f (c.rootProduct a (w.generator i)) =
      c.rootProduct (f a) (f (w.generator i))) ∧
    ∀ a, w.value target (f a) = w.value source a

instance {d : ℕ} (w : OrderSixtyFourMarkWords d) (c : Order128RootChart)
    (source target : Fin (2 ^ d)) (forward inverse : ℕ) :
    Decidable (w.Moves c source target forward inverse) := by
  unfold Moves
  infer_instance

variable {d : ℕ} {w : OrderSixtyFourMarkWords d} {c : Order128RootChart}

local notation "factor" => order64DecodedCocycle c.parentIndex c.parentRoot

/-- The packed label of an element of the root model. -/
def label (h : IsCentralTwoCocycle factor) : centralTwoModel factor h ≃ Fin 64 :=
  order64RootLabels c.parentIndex

private theorem label_one (h : IsCentralTwoCocycle factor) : label h 1 = 0 := rfl

private theorem label_mul (h : IsCentralTwoCocycle factor) (hc : c.IsStoredRoot)
    (x y : centralTwoModel factor h) :
    label h (x * y) = c.rootProduct (label h x) (label h y) :=
  c.rootProduct_labels hc x y

private theorem label_word_prod (h : IsCentralTwoCocycle factor) (hc : c.IsStoredRoot)
    (t : List (Fin d)) :
    label h ((t.map fun i => (label h).symm (w.generator i)).prod) =
      (t.map w.generator).foldr c.rootProduct 0 := by
  induction t with
  | nil => exact label_one h
  | cons i t ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, label_mul h hc, ih,
      Equiv.apply_symm_apply]

private theorem word_spec (h : IsCentralTwoCocycle factor) (hw : w.Checked c)
    (x : centralTwoModel factor h) :
    (((w.word (label h x)).map fun i => (label h).symm (w.generator i)).prod) = x :=
  (label h).injective ((label_word_prod (w := w) h hw.1 _).trans (hw.2 (label h x)))

private theorem bit_tuple_surjective (d : ℕ) (hd : d ≤ 4) :
    Function.Surjective (fun (m : Fin (2 ^ d)) (i : Fin d) => BinaryPivot.bit m.val i) := by
  interval_cases d <;> decide +kernel

/-- Each character of the model is one of the codes on the chosen generators. -/
theorem exists_code (hw : w.Checked c) (hd : d ≤ 4)
    (h : IsCentralTwoCocycle factor) (χ : centralTwoModel factor h →* CentralTwo) :
    ∃ m : Fin (2 ^ d), ∀ x, (χ x).toAdd = w.value m (label h x) := by
  let gen (i : Fin d) := (label h).symm (w.generator i)
  obtain ⟨m, hm⟩ := bit_tuple_surjective d hd (fun i => (χ (gen i)).toAdd)
  have hword (t : List (Fin d)) :
      (χ ((t.map gen).prod)).toAdd = (t.map fun i => BinaryPivot.bit m.val i).sum := by
    induction t with
    | nil => simp
    | cons i t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul,
        toAdd_mul, ih, congrFun hm i]
  refine ⟨m, fun x => ?_⟩
  have hx := hword (w.word (label h x))
  have hw' : (((w.word (label h x)).map gen).prod) = x := word_spec h hw x
  rw [hw'] at hx
  exact hx

/-- A checked transport is realized by a group automorphism of the root model. -/
theorem exists_move (hw : w.Checked c) (h : IsCentralTwoCocycle factor)
    {source target : Fin (2 ^ d)} {forward inverse : ℕ}
    (hm : w.Moves c source target forward inverse) :
    ∃ e : centralTwoModel factor h ≃* centralTwoModel factor h,
      ∀ x, w.value target (label h (e x)) = w.value source (label h x) := by
  obtain ⟨hinv, hzero, hgen, hmark⟩ := hm
  let f := Order128RootChart.rootIsoLabel forward
  have hf : Function.Surjective f := Function.RightInverse.surjective hinv
  let f' := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf, hf⟩
  let e := (label h).trans (f'.trans (label h).symm)
  have he (x : centralTwoModel factor h) : label h (e x) = f (label h x) :=
    (label h).apply_symm_apply _
  have h₁ : e 1 = 1 := (label h).injective (by rw [he, label_one h]; exact hzero)
  let gen (i : Fin d) := (label h).symm (w.generator i)
  have hmul (x : centralTwoModel factor h) (i : Fin d) :
      e (x * gen i) = e x * e (gen i) := by
    apply (label h).injective
    rw [he, label_mul h hw.1, label_mul h hw.1, he, he]
    simpa only [gen, Equiv.apply_symm_apply] using hgen (label h x) i
  let u : centralTwoModel factor h ≃* centralTwoModel factor h :=
    { e with
      map_mul' := map_mul_of_generator_words gen (fun x => w.word (label h x))
        (word_spec h hw) e h₁ hmul }
  exact ⟨u, fun x => by simpa only [show u x = e x by rfl, he] using hmark (label h x)⟩

end OrderSixtyFourMarkWords
end Erdos1160

/-- info: 'Erdos1160.OrderSixtyFourMarkWords.exists_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.OrderSixtyFourMarkWords.exists_code

/-- info: 'Erdos1160.OrderSixtyFourMarkWords.exists_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.OrderSixtyFourMarkWords.exists_move

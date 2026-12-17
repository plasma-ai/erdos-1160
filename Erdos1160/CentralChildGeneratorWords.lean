module

public import Erdos1160.CentralTwoPositiveGeneratorWords
public import Erdos1160.CentralChildParentCoordinates

/-!
# Generator words for the prescribed lifts in a binary central extension
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.CentralChild

variable {Q I : Type} [Group Q] [Finite Q] {c : Q → Q → ZMod 2}

/-- The prescribed zero-coordinate generator lifts give a word tree on
every child with a nonzero tree-normalized parent factor. -/
theorem exists_base_generator_words (hc : IsCentralTwoCocycle c) (w : CentralTwoGeneratorWords Q I)
    (hn : w.ColumnsNormalized c) (hz : c ≠ 0) :
    ∃ v : CentralTwoGeneratorWords (Model hc) I, v.generator = fun i => base hc (w.generator i) := by
  classical
  let g (i : I) := base hc (w.generator i)
  apply exists_generator_words_of_positive_words g
  · intro i j hij
    have he : w.generator i = w.generator j := congrArg Prod.fst hij
    simpa only [w.word_generator, List.cons.injEq, true_and, and_true] using congrArg w.word he
  · intro i hi
    have he : w.generator i = 1 := congrArg Prod.fst hi
    have h := congrArg w.word he
    simp [w.word_generator, w.word_one] at h
  let Pos (x : Model hc) := ∃ l : List I, (l.map g).prod = x
  have hmul {x y : Model hc} (hx : Pos x) (hy : Pos y) : Pos (x * y) := by
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := hy
    exact ⟨l ++ k, by simp⟩
  have hbase (a : Q) : Pos (base hc a) := by
    induction a using WellFounded.induction (measure fun q => (w.word q).length).wf with
    | h a ih =>
      by_cases ha : a = 1
      · exact ⟨[], by subst a; rfl⟩
      · obtain ⟨p, i, hprod, hword⟩ := w.word_step a ha
        have hlt : (w.word p).length < (w.word a).length := by simp [hword]
        have hnorm := hn p i (hprod ▸ hword)
        have h : base hc p * g i = base hc a := by
          change (p * w.generator i, 0 + 0 + c p (w.generator i)) = (a, 0)
          rw [← hprod, hnorm, zero_add, zero_add]
        rw [← h]
        exact hmul (ih p hlt) ⟨[i], by simp⟩
  obtain ⟨a, b, hab⟩ : ∃ a b, c a b = 1 := by
    by_contra! h
    exact hz (funext fun a => funext fun b =>
      ((show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) _).resolve_right (h a b))
  have hpair (s : ZMod 2) : Pos (point hc (a * b) s) := by
    rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) s with rfl | rfl
    · exact hbase (a * b)
    · have he : base hc a * base hc b = point hc (a * b) 1 := by
        change (a * b, 0 + 0 + c a b) = (a * b, 1)
        rw [hab, zero_add, zero_add]
      exact he ▸ hmul (hbase a) (hbase b)
  rintro ⟨q, j⟩
  let p := (a * b)⁻¹ * q
  have h : point hc (a * b) (j - c (a * b) p) * base hc p = point hc q j := by
    change ((a * b) * p, j - c (a * b) p + 0 + c (a * b) p) = (q, j)
    rw [show (a * b) * p = q from mul_inv_cancel_left _ _, add_zero, sub_add_cancel]
  change Pos (point hc q j)
  rw [← h]
  exact hmul (hpair _) (hbase p)

end Erdos1160.CentralChild

/-- info: 'Erdos1160.CentralChild.exists_base_generator_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralChild.exists_base_generator_words

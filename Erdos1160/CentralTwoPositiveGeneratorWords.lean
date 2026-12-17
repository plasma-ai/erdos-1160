module

public import Erdos1160.CentralTwoGeneratorColumns
meta import Lean.Elab.Tactic.Omega

/-!
# Consistent generator words for a prescribed tuple
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- Positive words in distinct nonidentity generators admit a predecessor
tree containing the prescribed singleton word for each generator. -/
theorem exists_generator_words_of_positive_words {G I : Type*} [Group G] (g : I → G)
    (hinj : Function.Injective g) (hne : ∀ i, g i ≠ 1)
    (hp : ∀ x : G, ∃ l : List I, (l.map g).prod = x) :
    ∃ v : CentralTwoGeneratorWords G I, v.generator = g := by
  classical
  have hex (x : G) : ∃ n, ∃ l : List I, l.length = n ∧ (l.map g).prod = x := by
    obtain ⟨l, hl⟩ := hp x
    exact ⟨_, l, rfl, hl⟩
  let d (x : G) := Nat.find (hex x)
  have hmin (l : List I) : d (l.map g).prod ≤ l.length := Nat.find_min' _ ⟨l, rfl, rfl⟩
  have hzero (x : G) : d x = 0 ↔ x = 1 := by
    constructor
    · intro h
      obtain ⟨l, hl, hprod⟩ := Nat.find_spec (hex x)
      have he : l = [] := List.length_eq_zero_iff.mp (hl.trans h)
      simpa [he] using hprod.symm
    · rintro rfl
      simpa using hmin []
  have hstep (x : G) (hx : x ≠ 1) : ∃ p i, x = p * g i ∧ d x = d p + 1 := by
    obtain ⟨l, hl, hprod⟩ := Nat.find_spec (hex x)
    rcases l.eq_nil_or_concat with rfl | ⟨l, i, rfl⟩
    · exact (hx (by simpa using hprod.symm)).elim
    · let p := (l.map g).prod
      have hm : x = p * g i := by simpa [List.concat_eq_append, p] using hprod.symm
      have hd : l.length + 1 = d x := by simpa [List.concat_eq_append, d] using hl
      refine ⟨p, i, hm, ?_⟩
      obtain ⟨s, hs, hsp⟩ := Nat.find_spec (hex p)
      have hs' : s.length = d p := hs
      have hb := hmin (s ++ [i])
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, hsp, ← hm, List.length_append, List.length_cons, List.length_nil] at hb
      have ha : d p ≤ l.length := hmin l
      omega
  choose pred idx hpred hdist using hstep
  let walk : ℕ → G → List I := Nat.rec (fun _ => []) fun _ prev x =>
    if h : x = 1 then [] else prev (pred x h) ++ [idx x h]
  let word (x : G) := walk (d x) x
  have hone : word 1 = [] := by simp [word, (hzero 1).mpr rfl, walk]
  have hedge (x : G) (hx : x ≠ 1) : word x = word (pred x hx) ++ [idx x hx] := by
    unfold word
    rw [hdist x hx]
    simp [walk, hx]
  have hgen (i : I) : word (g i) = [i] := by
    have hx := hne i
    have hd : d (g i) ≤ 1 := by simpa using hmin [i]
    have hd' := hdist (g i) hx
    have hp₁ := (hzero _).mp (show d (pred (g i) hx) = 0 by omega)
    have hi := hinj (by simpa [hp₁] using hpred (g i) hx)
    simp [hedge _ hx, hp₁, hone, ← hi]
  refine ⟨⟨g, word, hone, hgen, ?_, fun x hx => ⟨_, _, hpred x hx, hedge x hx⟩⟩, rfl⟩
  intro x
  induction x using WellFounded.induction (measure d).wf with
  | h x ih =>
    by_cases hx : x = 1
    · simp [hx, hone]
    · have hd : d (pred x hx) < d x := by have := hdist x hx; omega
      simpa only [hedge x hx, List.map_append, List.prod_append, ih (pred x hx) hd,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using (hpred x hx).symm

end Erdos1160

/-- info: 'Erdos1160.exists_generator_words_of_positive_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generator_words_of_positive_words

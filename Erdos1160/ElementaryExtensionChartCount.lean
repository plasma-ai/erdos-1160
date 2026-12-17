module

public import Erdos1160.ElementaryExtensionChart

/-!
# Bounds from ordered extension data

At a fixed marked action, count the permitted square and swap values
in the ordered word chart.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory
open scoped BigOperators

/-- A swap position in an ordered generator chart. -/
abbrev ElementarySwapPosition (ι : Type*) [LT ι] :=
  {p : ι × ι // p.1 < p.2}

/-- The cardinality of the allowed data bounds the number of extension classes. -/
theorem gWith_elementary_extension_chart_le {N Q ι : Type} [Group N] [Group Q]
    [Finite N] [Fintype ι] [LinearOrder ι]
    (P : FiniteGrp.{0} → Prop) (n : ℕ) (α : ι → MulAut N)
    (A : ι → Set N) (B : ElementarySwapPosition ι → Set N)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : ι → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        (∀ i, S.conjAct (x i) = α i) ∧
        (∀ i, ∃ a : A i, x i ^ 2 = S.inl a) ∧
        ∀ p : ElementarySwapPosition ι, ∃ b : B p,
          x p.val.2 * x p.val.1 = S.inl b * (x p.val.1 * x p.val.2)) :
    gWith P n ≤ (∏ i : ι, Nat.card (A i)) *
      (∏ p : ElementarySwapPosition ι, Nat.card (B p)) := by
  classical
  let C := classesWith P n
  let : Finite C := (classesWith_finite P n).to_subtype
  have hrep (c : C) : ∃ E : FiniteGrp.{0}, Nat.card E = n ∧ P E ∧ cls E = c.val := by
    obtain ⟨E, ⟨hE, hPE⟩, hcls⟩ := c.property
    exact ⟨E, hE, hPE, hcls⟩
  choose E hE hPE hcls using hrep
  choose S x hbij hact hsq hswap using fun c => hP (E c) (hE c) (hPE c)
  choose a ha using hsq
  choose b hb using hswap
  let code (c : C) : ((i : ι) → A i) × ((p : ElementarySwapPosition ι) → B p) := (a c, b c)
  have hinj : Function.Injective code := by
    intro c c' h
    have ha' (i : ι) : a c i = a c' i := congrFun (congrArg Prod.fst h) i
    have hb' (p : ElementarySwapPosition ι) : b c p = b c' p := congrFun (congrArg Prod.snd h) p
    have he := mulEquiv_of_same_elementary_lifts (S c) (S c') (x c) (x c')
      (fun i => (hact c i).trans (hact c' i).symm)
      (fun i => ⟨a c i, ha c i, by simpa only [ha' i] using ha c' i⟩)
      (fun i j hij => by
        let p : ElementarySwapPosition ι := ⟨(i, j), hij⟩
        exact ⟨b c p, hb c p, by simpa only [hb' p] using hb c' p⟩)
      (hbij c) (hbij c')
    apply Subtype.ext
    exact (hcls c).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls c'))
  have hcard : Nat.card C = gWith P n := Nat.card_coe_set_eq _
  calc
    _ = Nat.card C := hcard.symm
    _ ≤ Nat.card (((i : ι) → A i) × ((p : ElementarySwapPosition ι) → B p)) :=
      Nat.card_le_card_of_injective code hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_pi, Nat.card_pi]

end Erdos1160

/-- info: 'Erdos1160.gWith_elementary_extension_chart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_elementary_extension_chart_le

module

public import Erdos1160.RankSixElementaryCyclicAction
import Erdos1160.SingleActiveExtension

/-!
# Ordered charts of cyclic Frattini kernels with a rotation

The rotation identifies square and swap coordinates on two pairs of lifts.
Restricting to one coordinate from each prescribed pair gives an explicit
count of the marked charts.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

local notation "C₄" => Multiplicative (ZMod 4)

/-- A rank-six binary extension with a cyclic kernel, one inversion lift,
and a rotation preserving the indicated lift coordinates. -/
def HasRankSixCyclicRotatingChart (E : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension C₄ E RankSixBinaryQuotient) (x : Fin 6 → E) (a : MulAut E),
    Function.Bijective (elementaryExtensionWord S x) ∧
    S.conjAct (x 0) = MulEquiv.inv C₄ ∧ (∀ i ≠ 0, S.conjAct (x i) = 1) ∧
    (∀ z, a (S.inl z) = S.inl z) ∧
    a (x 0) = x 0 ∧ a (x 1) = x 1 ∧ a (x 2) = x 3 ∧ a (x 4) = x 5

private abbrev Swap := ElementarySwapPosition (Fin 6)

private abbrev Fixed := {z : C₄ // MulEquiv.inv C₄ z = z}

private def passiveLifts : Fin 3 → Fin 6 :=
  ![1, 2, 4]

private def activeSwaps (j : Fin 3) : Swap :=
  ⟨(0, passiveLifts j), by fin_cases j <;> decide⟩

private def swap (i j : Fin 6) (h : i < j := by decide) : Swap :=
  ⟨(i, j), h⟩

private def passiveSwaps : Fin 7 → Swap :=
  ![swap 1 2, swap 1 4, swap 2 3, swap 2 4, swap 2 5, swap 3 4, swap 4 5]

private theorem swap_cover :
    ∀ p : Swap, (∃ i, activeSwaps i = p) ∨ (∃ i, passiveSwaps i = p) ∨
      p = swap 0 3 ∨ p = swap 0 5 ∨ p = swap 1 3 ∨ p = swap 1 5 ∨ p = swap 3 5 := by
  decide +kernel

private theorem square_coordinates {E : Type*} [Group E]
    (S : GroupExtension C₄ E RankSixBinaryQuotient) (x : Fin 6 → E) (i : Fin 6) :
    ∃ a : C₄, x i ^ 2 = S.inl a := by
  have hk : x i ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x i ^ 2) = 1
    rw [map_pow, rankSixBinaryQuotient_square]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  exact ⟨a, ha.symm⟩

private theorem swap_coordinates {E : Type*} [Group E]
    (S : GroupExtension C₄ E RankSixBinaryQuotient) (x : Fin 6 → E) (p : Swap) :
    ∃ b : C₄, x p.val.2 * x p.val.1 = S.inl b * (x p.val.1 * x p.val.2) := by
  let y := x p.val.1
  let z := x p.val.2
  have hk : z * y * (y * z)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (z * y * (y * z)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom z) (S.rightHom y), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  exact ⟨b, by change z * y = S.inl b * (y * z); rw [hb, inv_mul_cancel_right]⟩

private theorem rotated_square_coordinate {E : Type*} [Group E]
    (S : GroupExtension C₄ E RankSixBinaryQuotient) (x : Fin 6 → E)
    (a : MulAut E) (ha : ∀ z, a (S.inl z) = S.inl z)
    (s : Fin 6 → C₄) (hs : ∀ i, x i ^ 2 = S.inl (s i))
    (i j : Fin 6) (h : a (x i) = x j) : s i = s j := by
  have he := congrArg (fun z : E => a z) (hs i)
  simp only [map_pow, ha, h] at he
  exact S.inl_injective (he.symm.trans (hs j))

private theorem rotated_swap_coordinate {E : Type*} [Group E]
    (S : GroupExtension C₄ E RankSixBinaryQuotient) (x : Fin 6 → E)
    (a : MulAut E) (ha : ∀ z, a (S.inl z) = S.inl z)
    (b : Swap → C₄) (hb : ∀ p, x p.val.2 * x p.val.1 = S.inl (b p) * (x p.val.1 * x p.val.2))
    (p q : Swap) (h₁ : a (x p.val.1) = x q.val.1) (h₂ : a (x p.val.2) = x q.val.2) :
    b p = b q := by
  have he := congrArg (fun z : E => a z) (hb p)
  simp only [map_mul, ha, h₁, h₂] at he
  exact S.inl_injective (mul_right_cancel (he.symm.trans (hb q)))

private theorem card_cyclic_four : Nat.card C₄ = 4 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem card_fixed_le_two : Nat.card Fixed ≤ 2 := by
  apply card_fixed_automorphism_order_four_le card_cyclic_four
  intro h
  have h₁ := congrArg (fun a : MulAut C₄ => a (Multiplicative.ofAdd (1 : ZMod 4))) h
  exact (by decide +kernel : ((-1 : ZMod 4) : ZMod 4) ≠ 1) (congrArg Multiplicative.toAdd h₁)

/-- At most twenty independent binary choices remain in the cyclic rotation chart. -/
theorem gWith_rank_six_cyclic_rotating_chart_le (n : ℕ) :
    gWith HasRankSixCyclicRotatingChart n ≤ 2 ^ 20 := by
  classical
  let C := classesWith HasRankSixCyclicRotatingChart n
  let : Finite C := (classesWith_finite HasRankSixCyclicRotatingChart n).to_subtype
  have hrep (c : C) : ∃ E : FiniteGrp.{0},
      HasRankSixCyclicRotatingChart E ∧ cls E = c.val := by
    obtain ⟨E, ⟨_, hE⟩, hE'⟩ := c.property
    exact ⟨E, hE, hE'⟩
  choose E hE hcls using hrep
  choose S x a hbij hact hp hkernel h0 h1 h2 h4 using hE
  choose s hs using fun c (i : Fin 6) => square_coordinates (S c) (x c) i
  choose b hb using fun c (p : Swap) => swap_coordinates (S c) (x c) p
  have hs0 (c : C) : MulEquiv.inv C₄ (s c 0) = s c 0 := by
    simpa only [hact c] using fixed_square_of_active_lift (S c) (x c 0) (s c 0) (hs c 0)
  have hbPassive (c : C) (p : Swap) (h : p.val.1 ≠ 0) :
      MulEquiv.inv C₄ (b c p) = b c p := by
    have hj : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
    simpa only [hact c] using fixed_swap_of_passive_lifts (S c) (x c 0) _ _
      (hp c _ h) (hp c _ hj) (b c p) (hb c p)
  have hretained (i : Fin 7) : (passiveSwaps i).val.1 ≠ 0 := by
    fin_cases i <;> decide
  let Data := Fixed × (Fin 3 → C₄) × (Fin 3 → C₄) × (Fin 7 → Fixed)
  let code (c : C) : Data :=
    (⟨s c 0, hs0 c⟩, fun i => s c (passiveLifts i), fun i => b c (activeSwaps i),
      fun i => ⟨b c (passiveSwaps i), hbPassive c _ (hretained i)⟩)
  have hrotateS (c : C) :
      s c 2 = s c 3 ∧ s c 4 = s c 5 :=
    ⟨rotated_square_coordinate (S c) (x c) (a c) (hkernel c) (s c) (hs c) 2 3 (h2 c),
      rotated_square_coordinate (S c) (x c) (a c) (hkernel c) (s c) (hs c) 4 5 (h4 c)⟩
  have hrotateB (c : C) :
      b c (activeSwaps 1) = b c (swap 0 3) ∧
      b c (activeSwaps 2) = b c (swap 0 5) ∧
      b c (passiveSwaps 0) = b c (swap 1 3) ∧
      b c (passiveSwaps 1) = b c (swap 1 5) ∧
      b c (passiveSwaps 3) = b c (swap 3 5) := by
    have hrot := rotated_swap_coordinate (S c) (x c) (a c) (hkernel c) (b c) (hb c)
    exact ⟨hrot _ _ (h0 c) (h2 c), hrot _ _ (h0 c) (h4 c), hrot _ _ (h1 c) (h2 c),
      hrot _ _ (h1 c) (h4 c), hrot _ _ (h2 c) (h4 c)⟩
  have hinj : Function.Injective code := by
    intro c c' h
    have he0 : s c 0 = s c' 0 := congrArg (fun t : Data => t.1.val) h
    have heS (i : Fin 3) : s c (passiveLifts i) = s c' (passiveLifts i) :=
      congrArg (fun t : Data => t.2.1 i) h
    have hsEq (i : Fin 6) : s c i = s c' i := by
      fin_cases i
      · exact he0
      · exact heS 0
      · exact heS 1
      · exact (hrotateS c).1.symm.trans ((heS 1).trans (hrotateS c').1)
      · exact heS 2
      · exact (hrotateS c).2.symm.trans ((heS 2).trans (hrotateS c').2)
    have heActive (i : Fin 3) : b c (activeSwaps i) = b c' (activeSwaps i) :=
      congrArg (fun t : Data => t.2.2.1 i) h
    have hePassive (i : Fin 7) : b c (passiveSwaps i) = b c' (passiveSwaps i) :=
      congrArg (fun t : Data => (t.2.2.2 i).val) h
    have hbEq (p : Swap) : b c p = b c' p := by
      rcases swap_cover p with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl
      · exact heActive i
      · exact hePassive i
      · exact (hrotateB c).1.symm.trans ((heActive 1).trans (hrotateB c').1)
      · exact (hrotateB c).2.1.symm.trans ((heActive 2).trans (hrotateB c').2.1)
      · exact (hrotateB c).2.2.1.symm.trans ((hePassive 0).trans (hrotateB c').2.2.1)
      · exact (hrotateB c).2.2.2.1.symm.trans ((hePassive 1).trans (hrotateB c').2.2.2.1)
      · exact (hrotateB c).2.2.2.2.symm.trans ((hePassive 3).trans (hrotateB c').2.2.2.2)
    have he := mulEquiv_of_same_elementary_lifts (S c) (S c') (x c) (x c')
      (by
        intro i
        by_cases h : i = 0
        · subst i
          exact (hact c).trans (hact c').symm
        · exact (hp c i h).trans (hp c' i h).symm)
      (fun i => ⟨s c i, hs c i, by simpa only [hsEq i] using hs c' i⟩)
      (fun i j hij => by
        let p : Swap := ⟨(i, j), hij⟩
        exact ⟨b c p, hb c p, by simpa only [hbEq p] using hb c' p⟩)
      (hbij c) (hbij c')
    exact Subtype.ext ((hcls c).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls c')))
  calc
    _ = Nat.card C := (Nat.card_coe_set_eq _).symm
    _ ≤ Nat.card Data := Nat.card_le_card_of_injective code hinj
    _ = Nat.card Fixed * (4 ^ 3 * (4 ^ 3 * Nat.card Fixed ^ 7)) := by
      simp only [Data, Nat.card_prod, Nat.card_fun, Nat.card_fin, card_cyclic_four]
    _ ≤ 2 ^ 20 :=
      (Nat.mul_le_mul card_fixed_le_two
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_fixed_le_two _)))).trans
        (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.gWith_rank_six_cyclic_rotating_chart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_six_cyclic_rotating_chart_le

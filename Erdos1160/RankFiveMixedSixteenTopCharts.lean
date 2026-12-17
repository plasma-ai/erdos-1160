module

public import Erdos1160.AbelianExtensionTripleSwap
public import Erdos1160.RankFiveMixedSixteenInversionCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.SingleActiveExtension
import Mathlib.Data.Fin.VecNotation
import all Erdos1160.NormalizedElementaryActiveExtension

/-!
# Mixed rank-five charts whose actions are trivial modulo doubles

The four non-inversion action patterns are marked by a first action
reading one elementary coordinate. The corresponding swaps can all be
reduced modulo the order-two subgroup of the cyclic coordinate.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₅" => RankFiveInversionBinaryQuotient

local instance mixedSixteenTopFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance mixedSixteenTopDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

/-- The four row functionals used in the projected-identity charts. -/
def mixedSixteenTopRead (i : Fin 4) (a : N₁₆) : ZMod 2 :=
  ![0, inversionSixteenParity a, a.toAdd.2 0, a.toAdd.2 1] i

private abbrev read := mixedSixteenTopRead

/-- Multiples of the double of the cyclic generator. -/
def mixedSixteenTopTag (b : ZMod 2) : N₁₆ := Multiplicative.ofAdd ((if b = 0 then 0 else 2), 0)

private abbrev tag := mixedSixteenTopTag

private theorem tag_add : ∀ u v : ZMod 2, tag (u + v) = tag u * tag v := by decide +kernel

private theorem tag_zero : tag 0 = 1 := by decide +kernel

private theorem tag_injective : Function.Injective tag := by
  exact (by decide +kernel : ∀ u v : ZMod 2, tag u = tag v → u = v)

private theorem square_eq_tag : ∀ a : N₁₆, a * a = tag (inversionSixteenParity a) := by
  decide +kernel

private theorem read_inv : ∀ (i : Fin 4) (a : N₁₆), read i a⁻¹ = read i a := by decide +kernel

private theorem parity_inv : ∀ a : N₁₆, inversionSixteenParity a⁻¹ = inversionSixteenParity a := by
  decide +kernel

/-- The underlying map of a top-row action. -/
def mixedSixteenTopMap (i : Fin 4) (a : N₁₆) : N₁₆ :=
  mixedSixteenTopTag (mixedSixteenTopRead i a) * a

theorem mixedSixteenTopMap_mul : ∀ (i : Fin 4) (a b : N₁₆),
    mixedSixteenTopMap i (a * b) = mixedSixteenTopMap i a * mixedSixteenTopMap i b := by
  decide +kernel

theorem mixedSixteenTopMap_involutive : ∀ (i : Fin 4) (a : N₁₆), mixedSixteenTopMap i (mixedSixteenTopMap i a) = a := by
  decide +kernel

/-- Add the chosen row functional times the double of the cyclic generator. -/
def mixedSixteenTopAction (i : Fin 4) : MulAut N₁₆ where
  toFun := mixedSixteenTopMap i
  invFun := mixedSixteenTopMap i
  left_inv := mixedSixteenTopMap_involutive i
  right_inv := mixedSixteenTopMap_involutive i
  map_mul' := mixedSixteenTopMap_mul i

/-- The action changes the cyclic coordinate by the indicated double. -/
theorem mixedSixteenTopAction_toAdd (i : Fin 4) (a : N₁₆) :
    (mixedSixteenTopAction i a).toAdd =
      (a.toAdd.1 + (if mixedSixteenTopRead i a = 0 then 0 else 2), a.toAdd.2) := by
  exact (by decide +kernel : ∀ (j : Fin 4) (b : N₁₆),
    (mixedSixteenTopAction j b).toAdd =
      (b.toAdd.1 + (if mixedSixteenTopRead j b = 0 then 0 else 2), b.toAdd.2)) i a

private abbrev α := mixedSixteenTopAction

@[simp] theorem mixedSixteenTopAction_zero : mixedSixteenTopAction 0 = 1 := by
  apply MulEquiv.ext
  exact (by decide +kernel : ∀ a : N₁₆, α 0 a = a)

private theorem topAction_fixed_iff (i : Fin 4) (a : N₁₆) : α i a = a ↔ read i a = 0 := by
  constructor
  · intro h
    apply tag_injective
    have h' : tag (read i a) * a = a := h
    exact (mul_right_cancel (h'.trans (one_mul a).symm)).trans tag_zero.symm
  · intro h
    change tag (read i a) * a = a
    rw [h, tag_zero, one_mul]

/-- The four non-inversion marked rows consist of the nonzero elementary
row functionals and the cyclic parity functional. -/
def mixedSixteenTopRow (k : Fin 4) (i : Fin 5) : Fin 4 :=
  (![![2, 0, 0, 0, 0], ![2, 1, 0, 0, 0], ![2, 3, 0, 0, 0], ![2, 3, 1, 0, 0]] :
    Fin 4 → Fin 5 → Fin 4) k i

private abbrev row := mixedSixteenTopRow

private theorem row_zero (k : Fin 4) : row k 0 = 2 :=
  (by decide +kernel : ∀ j : Fin 4, row j 0 = 2) k

/-- A fixed non-inversion marking for an action trivial modulo doubles. -/
def RankFiveMixedSixteenTopChart (k : Fin 4) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N₁₆ P Q₅) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
    ∀ i, S.conjAct (x i) = mixedSixteenTopAction (mixedSixteenTopRow k i)

/-- The union of the four non-inversion markings. -/
def RankFiveMixedSixteenTopCharts (P : FiniteGrp.{0}) : Prop :=
  ∃ k : Fin 4, RankFiveMixedSixteenTopChart k P

private def small (a : N₁₆) : Prop := a.toAdd.1.val < 2

private instance (a : N₁₆) : Decidable (small a) := inferInstanceAs (Decidable (_ < 2))

private theorem top_small_swap :
    ∀ b : N₁₆, ∃ c : N₁₆, small (c * (α 2 c)⁻¹ * b) := by
  decide +kernel

private theorem top_lift_square {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅) (x : P) :
    ∃ a : N₁₆, x ^ 2 = S.inl a := by
  have hm : x ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x ^ 2) = 1
    rw [map_pow, rankFiveInversionBinaryQuotient_square]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hm)
  exact ⟨a, ha.symm⟩

private theorem top_lift_swap {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅) (x y : P) :
    ∃ b : N₁₆, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem normalized_top_lifts {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅)
    (k : Fin 4) (x : Fin 5 → P) (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hx : ∀ i, S.conjAct (x i) = α (row k i)) :
    ∃ y : Fin 5 → P, Function.Bijective (elementaryExtensionWord S y) ∧
      (∀ i, S.conjAct (y i) = α (row k i)) ∧ ∀ j ≠ 0,
        ∃ b : N₁₆, y j * y 0 = S.inl b * (y 0 * y j) ∧ small b := by
  classical
  have ha : S.conjAct (x 0) = α 2 := (hx 0).trans (congrArg α (row_zero k))
  have hh (j : Fin 5) : ∃ c b : N₁₆,
      (S.inl c * x j) * x 0 = S.inl b * (x 0 * (S.inl c * x j)) ∧ small b := by
    obtain ⟨b, hb⟩ := top_lift_swap S (x 0) (x j)
    obtain ⟨c, hc⟩ := top_small_swap b
    exact ⟨c, _, change_activeSwap S _ _ _ ha b c hb, hc⟩
  choose c b hb using hh
  let y (i : Fin 5) := if i = 0 then x i else S.inl (c i) * x i
  have hy (i : Fin 5) : S.rightHom (y i) = S.rightHom (x i) := by
    by_cases hi : i = 0 <;> simp [y, hi, S.rightHom_inl]
  refine ⟨y, elementaryExtensionWord_bijective_congr S x y hy hbij, fun i => ?_, fun j hj => ?_⟩
  · calc
      S.conjAct (y i) = S.conjAct (x i) := by
        simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hy i]
      _ = α (row k i) := hx i
  · exact ⟨b j, by simpa only [y, ite_eq_right hj, ite_eq_left rfl] using (hb j).1, (hb j).2⟩

private theorem top_norm_read {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅)
    (x y : P) (i j : Fin 4) (hx : S.conjAct x = α i) (hy : S.conjAct y = α j)
    (a b : N₁₆) (ha : x ^ 2 = S.inl a) (hb : y * x = S.inl b * (x * y)) :
    inversionSixteenParity b + read i b = read j a := by
  have h := extension_square_norm_deviation_of_swap S x y a b ha hb
  rw [hx, hy] at h
  apply tag_injective
  calc
    tag (inversionSixteenParity b + read i b) = (b * b) * tag (read i b) := by rw [tag_add, square_eq_tag]
    _ = b * α i b := by change (b * b) * tag (read i b) = b * (tag (read i b) * b); ac_rfl
    _ = α j a * a⁻¹ := h.symm
    _ = tag (read j a) := by change (tag (read j a) * a) * a⁻¹ = _; rw [mul_inv_cancel_right]

private theorem top_swap_reads {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅)
    (x y : P) (i j : Fin 4) (hx : S.conjAct x = α i) (hy : S.conjAct y = α j)
    (a c b : N₁₆) (ha : x ^ 2 = S.inl a) (hc : y ^ 2 = S.inl c)
    (hb : y * x = S.inl b * (x * y)) :
    inversionSixteenParity b + read i b = read j a ∧
    inversionSixteenParity b + read j b = read i c := by
  have hb' : x * y = S.inl b⁻¹ * (y * x) := by
    rw [hb, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  refine ⟨top_norm_read S x y i j hx hy a b ha hb, ?_⟩
  have h := top_norm_read S y x j i hy hx c b⁻¹ hc hb'
  rwa [parity_inv, read_inv] at h

private theorem top_triple_read {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅)
    (x y z : P) (i j : Fin 4) (hx : S.conjAct x = α 2) (hy : S.conjAct y = α i)
    (hz : S.conjAct z = α j) (a b c : N₁₆)
    (ha : y * x = S.inl a * (x * y)) (hb : z * x = S.inl b * (x * z))
    (hc : z * y = S.inl c * (y * z)) :
    read 2 c = read i b + read j a := by
  have he := extension_triple_swap S x y z a b c ha hb hc
  rw [hx, hy, hz] at he
  have ht : tag (read i b) * (a * b * c) = tag (read j a + read 2 c) * (a * b * c) := by
    calc
      _ = c * α i b * a := by change _ = c * (tag (read i b) * b) * a; ac_rfl
      _ = α j a * b * α 2 c := he
      _ = _ := by
        change (tag (read j a) * a) * b * (tag (read 2 c) * c) = _
        rw [tag_add]
        ac_rfl
  have hread := tag_injective (mul_right_cancel ht)
  rw [hread, add_comm (read j a) (read 2 c), add_assoc, CharTwo.add_self_eq_zero, add_zero]

private def SquareCode (k : Fin 4) (i : Fin 5) (a : N₁₆) : Prop :=
  read (row k i) a = 0 ∧ (k = 1 ∧ i = 1 → read 2 a = 0)

private def FirstCode (k : Fin 4) (j : Fin 5) (r s : ZMod 2) (b : N₁₆) : Prop :=
  if j = 0 then b = 1 else
    small b ∧ inversionSixteenParity b + read 2 b = r ∧ inversionSixteenParity b + read (row k j) b = s

private def RestCode (k : Fin 4) (p : ElementarySwapPosition (Fin 5)) (u v w : ZMod 2) (b : N₁₆) : Prop :=
  inversionSixteenParity b + read (row k p.val.1) b = u ∧
  inversionSixteenParity b + read (row k p.val.2) b = v ∧ read 2 b = w ∧
  (row k p.val.1 = 0 ∧ row k p.val.2 = 0 → ∀ i : Fin 5, read (row k i) b = 0)

private instance (k : Fin 4) (i : Fin 5) (a : N₁₆) : Decidable (SquareCode k i a) := by
  unfold SquareCode
  infer_instance

private instance (k : Fin 4) (i : Fin 5) (r s : ZMod 2) (a : N₁₆) : Decidable (FirstCode k i r s a) := by
  unfold FirstCode
  infer_instance

private instance (k : Fin 4) (p : ElementarySwapPosition (Fin 5)) (u v w : ZMod 2) (a : N₁₆) :
    Decidable (RestCode k p u v w a) := by
  unfold RestCode
  infer_instance

private abbrev Squares (k : Fin 4) := (i : Fin 5) → {a : N₁₆ // SquareCode k i a}

private abbrev FirstSwaps (k : Fin 4) (s : Squares k) :=
  (j : Fin 5) → {b : N₁₆ // FirstCode k j (read (row k j) (s 0)) (read 2 (s j)) b}

private abbrev MarkedCode (k : Fin 4) := Σ s : Squares k, FirstSwaps k s

private def restSet (k : Fin 4) (c : MarkedCode k) (p : ElementarySwapPosition (Fin 5)) : Set N₁₆ :=
  {b | RestCode k p (read (row k p.val.2) (c.1 p.val.1)) (read (row k p.val.1) (c.1 p.val.2))
    (read (row k p.val.1) (c.2 p.val.2) + read (row k p.val.2) (c.2 p.val.1)) b}

private def CompleteTopChart (k : Fin 4) (c : MarkedCode k) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N₁₆ P Q₅) (y : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S y) ∧
    (∀ i, S.conjAct (y i) = α (row k i)) ∧ (∀ i, y i ^ 2 = S.inl (c.1 i)) ∧
    (∀ j ≠ 0, y j * y 0 = S.inl (c.2 j) * (y 0 * y j)) ∧
    ∀ p : ElementarySwapPosition (Fin 5), p.val.1 ≠ 0 →
      ∃ b : restSet k c p, y p.val.2 * y p.val.1 = S.inl b * (y p.val.1 * y p.val.2)

private theorem complete_top_chart_cover (k : Fin 4) {P : FiniteGrp.{0}}
    (h : RankFiveMixedSixteenTopChart k P) : ∃ c, CompleteTopChart k c P := by
  classical
  obtain ⟨S, x, hbij, hx⟩ := h
  obtain ⟨y, hbij', hy, hsw⟩ := normalized_top_lifts S k x hbij hx
  choose a ha using fun i : Fin 5 => top_lift_square S (y i)
  have hs (i : Fin 5) : SquareCode k i (a i) := by
    constructor
    · apply (topAction_fixed_iff _ _).mp
      rw [← hy i]
      exact fixed_square_of_active_lift S (y i) (a i) (ha i)
    · rintro ⟨hk, hi⟩
      subst k
      subst i
      obtain ⟨b, hb⟩ := top_lift_swap S (y 0) (y 1)
      have hn := (top_swap_reads S _ _ _ _ (hy 0) (hy 1) _ _ _ (ha 0) (ha 1) hb).2
      change inversionSixteenParity b + inversionSixteenParity b = read 2 (a 1) at hn
      rw [CharTwo.add_self_eq_zero] at hn
      exact hn.symm
  let s : Squares k := fun i => ⟨a i, hs i⟩
  have hf (j : Fin 5) : ∃ b : N₁₆,
      FirstCode k j (read (row k j) (s 0)) (read 2 (s j)) b ∧
      (j ≠ 0 → y j * y 0 = S.inl b * (y 0 * y j)) := by
    by_cases hj : j = 0
    · subst j
      exact ⟨1, by simp [FirstCode], by simp⟩
    · obtain ⟨b, hb, hbn⟩ := hsw j hj
      have hreads := top_swap_reads S _ _ _ _ (hy 0) (hy j) _ _ _ (ha 0) (ha j) hb
      rw [row_zero] at hreads
      refine ⟨b, ?_, fun _ => hb⟩
      rw [FirstCode, ite_eq_right hj]
      exact ⟨hbn, hreads⟩
  choose t ht using hf
  let c : MarkedCode k := ⟨s, fun j => ⟨t j, (ht j).1⟩⟩
  have hzero : S.conjAct (y 0) = α 2 := (hy 0).trans (congrArg α (row_zero k))
  refine ⟨c, S, y, hbij', hy, ha, fun j hj => (ht j).2 hj, fun p hi => ?_⟩
  let i := p.val.1
  let j := p.val.2
  have hj : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
  obtain ⟨b, hb⟩ := top_lift_swap S (y i) (y j)
  refine ⟨⟨b, ?_⟩, hb⟩
  change RestCode k p (read (row k j) (a i)) (read (row k i) (a j))
    (read (row k i) (t j) + read (row k j) (t i)) b
  have hr := top_swap_reads S _ _ _ _ (hy i) (hy j) _ _ _ (ha i) (ha j) hb
  have ht' := top_triple_read S _ _ _ _ _ hzero (hy i) (hy j) _ _ _
    ((ht i).2 hi) ((ht j).2 hj) hb
  refine ⟨hr.1, hr.2, ht', fun hh l => ?_⟩
  have hip : S.conjAct (y i) = 1 := by
    rw [hy, hh.1]
    exact mixedSixteenTopAction_zero
  have hjp : S.conjAct (y j) = 1 := by
    rw [hy, hh.2]
    exact mixedSixteenTopAction_zero
  have hfixed := fixed_swap_of_passive_lifts S (y l) (y i) (y j) hip hjp b hb
  rw [hy l] at hfixed
  exact (topAction_fixed_iff _ _).mp hfixed

private def squareBudget (k : Fin 4) (i : Fin 5) : ℕ :=
  if row k i = 0 then 16 else if k = 1 ∧ i = 1 then 4 else 8

private def firstBudget (k : Fin 4) (j : Fin 5) : ℕ :=
  if j = 0 then 1 else if row k j = 1 then 4 else 2

private def restBudget (k : Fin 4) (p : ElementarySwapPosition (Fin 5)) : ℕ :=
  if p.val.1 = 0 then 1
  else if row k p.val.1 = 0 ∧ row k p.val.2 = 0 then if 2 ≤ k.val then 2 else 4
  else if row k p.val.1 = 3 ∧ row k p.val.2 = 0 then 2 else 4

private theorem card_squareCode_le (k : Fin 4) (i : Fin 5) :
    Nat.card {a : N₁₆ // SquareCode k i a} ≤ squareBudget k i := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ (l : Fin 4) (j : Fin 5),
    Fintype.card {a : N₁₆ // SquareCode l j a} ≤ squareBudget l j) k i

private theorem card_firstCode_le (k : Fin 4) (j : Fin 5) (r s : ZMod 2) :
    Nat.card {a : N₁₆ // FirstCode k j r s a} ≤ firstBudget k j := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ (l : Fin 4) (i : Fin 5) (u v : ZMod 2),
    Fintype.card {a : N₁₆ // FirstCode l i u v a} ≤ firstBudget l i) k j r s

private theorem card_restCode_le (k : Fin 4) (p : ElementarySwapPosition (Fin 5))
    (h : p.val.1 ≠ 0) (u v w : ZMod 2) :
    Nat.card {a : N₁₆ // RestCode k p u v w a} ≤ restBudget k p := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ (l : Fin 4) (q : ElementarySwapPosition (Fin 5)),
    q.val.1 ≠ 0 → ∀ (a b c : ZMod 2),
    Fintype.card {d : N₁₆ // RestCode l q a b c d} ≤ restBudget l q) k p h u v w

private theorem card_markedCode_le (k : Fin 4) :
    Nat.card (MarkedCode k) ≤ (∏ i : Fin 5, squareBudget k i) * ∏ j : Fin 5, firstBudget k j := by
  classical
  let : Fintype (Squares k) := Fintype.ofFinite _
  have hs : Nat.card (Squares k) ≤ ∏ i : Fin 5, squareBudget k i := by
    change Nat.card ((i : Fin 5) → {a : N₁₆ // SquareCode k i a}) ≤ _
    rw [Nat.card_pi]
    exact Finset.prod_le_prod fun i _ => card_squareCode_le k i
  have hf (s : Squares k) : Nat.card (FirstSwaps k s) ≤ ∏ j : Fin 5, firstBudget k j := by
    change Nat.card ((j : Fin 5) → {b : N₁₆ // FirstCode k j (read (row k j) (s 0)) (read 2 (s j)) b}) ≤ _
    rw [Nat.card_pi]
    exact Finset.prod_le_prod fun j _ => card_firstCode_le k j _ _
  calc
    _ = ∑ s : Squares k, Nat.card (FirstSwaps k s) := Nat.card_sigma
    _ ≤ ∑ _s : Squares k, ∏ j : Fin 5, firstBudget k j := Finset.sum_le_sum fun s _ => hf s
    _ = Nat.card (Squares k) * ∏ j : Fin 5, firstBudget k j := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hs

private theorem completeTopChart_le (k : Fin 4) (c : MarkedCode k) (n : ℕ) :
    gWith (CompleteTopChart k c) n ≤ ∏ p : ElementarySwapPosition (Fin 5), restBudget k p := by
  classical
  let A (i : Fin 5) : Set N₁₆ := {(c.1 i).val}
  let B (p : ElementarySwapPosition (Fin 5)) : Set N₁₆ :=
    if p.val.1 = 0 then {(c.2 p.val.2).val} else restSet k c p
  have h := gWith_elementary_extension_chart_le (CompleteTopChart k c) n
    (fun i => α (row k i)) A B (by
      intro P _ h
      obtain ⟨S, y, hbij, hy, ha, hfirst, hrest⟩ := h
      refine ⟨S, y, hbij, hy, fun i => ⟨⟨_, by simp [A]⟩, ha i⟩, fun p => ?_⟩
      by_cases hi : p.val.1 = 0
      · have hj : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
        refine ⟨⟨c.2 p.val.2, by simp [B, hi]⟩, ?_⟩
        simpa only [hi] using hfirst p.val.2 hj
      · obtain ⟨b, hb⟩ := hrest p hi
        exact ⟨⟨b, by simpa only [B, ite_eq_right hi] using b.property⟩, hb⟩)
  have hA (i : Fin 5) : Nat.card (A i) = 1 := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_singleton _
  have hB (p : ElementarySwapPosition (Fin 5)) : Nat.card (B p) ≤ restBudget k p := by
    by_cases hi : p.val.1 = 0
    · simp only [B, restBudget, ite_eq_left hi]
      rw [Nat.card_coe_set_eq, Set.ncard_singleton]
    · simp only [B, ite_eq_right hi]
      exact card_restCode_le k p hi _ _ _
  simp only [hA, prod_const_one, one_mul] at h
  exact h.trans (Finset.prod_le_prod fun p _ => hB p)

/-- Sizes of the four independent square and swap budgets. -/
def mixedSixteenTopBudget (k : Fin 4) : ℕ := ![2 ^ 35, 2 ^ 34, 2 ^ 28, 2 ^ 31] k

private theorem top_budgets_fit (k : Fin 4) :
    ((∏ i : Fin 5, squareBudget k i) * ∏ j : Fin 5, firstBudget k j) *
      (∏ p : ElementarySwapPosition (Fin 5), restBudget k p) ≤ mixedSixteenTopBudget k := by
  exact (by decide +kernel : ∀ l : Fin 4,
    ((∏ i : Fin 5, squareBudget l i) * ∏ j : Fin 5, firstBudget l j) *
      (∏ p : ElementarySwapPosition (Fin 5), restBudget l p) ≤ mixedSixteenTopBudget l) k

/-- A fixed non-inversion top-row chart contributes at most its budget. -/
theorem gWith_rank_five_mixed_sixteen_top_chart_le (k : Fin 4) (n : ℕ) :
    gWith (RankFiveMixedSixteenTopChart k) n ≤ mixedSixteenTopBudget k := by
  classical
  let : Fintype (MarkedCode k) := Fintype.ofFinite _
  have h := Higman.gWith_le_sum_of_order_cover (CompleteTopChart k)
    (P := RankFiveMixedSixteenTopChart k) (n := n) (fun _ _ h => complete_top_chart_cover k h)
  calc
    _ ≤ ∑ c : MarkedCode k, gWith (CompleteTopChart k c) n := h
    _ ≤ ∑ _c : MarkedCode k, ∏ p : ElementarySwapPosition (Fin 5), restBudget k p :=
      Finset.sum_le_sum fun c _ => completeTopChart_le k c n
    _ = Nat.card (MarkedCode k) * ∏ p : ElementarySwapPosition (Fin 5), restBudget k p := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      rfl
    _ ≤ ((∏ i : Fin 5, squareBudget k i) * ∏ j : Fin 5, firstBudget k j) *
         ∏ p : ElementarySwapPosition (Fin 5), restBudget k p :=
      Nat.mul_le_mul_right _ (card_markedCode_le k)
    _ ≤ _ := top_budgets_fit k

/-- The four non-inversion charts with trivial projected action
contribute at most 53,955,526,656 classes. -/
theorem gWith_rank_five_mixed_sixteen_top_charts_le (n : ℕ) :
    gWith RankFiveMixedSixteenTopCharts n ≤ 53955526656 := by
  have h := Higman.gWith_le_sum_of_order_cover RankFiveMixedSixteenTopChart
    (P := RankFiveMixedSixteenTopCharts) (n := n) (fun _ _ h => h)
  calc
    _ ≤ ∑ k : Fin 4, gWith (RankFiveMixedSixteenTopChart k) n := h
    _ ≤ ∑ k : Fin 4, mixedSixteenTopBudget k :=
      Finset.sum_le_sum fun k _ => gWith_rank_five_mixed_sixteen_top_chart_le k n
    _ = _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_rank_five_mixed_sixteen_top_charts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_five_mixed_sixteen_top_charts_le

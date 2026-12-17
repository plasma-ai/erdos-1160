module

public import Erdos1160.AbelianBinaryExtensionNormChart
public import Erdos1160.RankFiveEightTwoTwoActionCodes
import Erdos1160.ElementaryExtensionSquareNorm
import all Erdos1160.NormalizedElementaryActiveExtension

/-!
# Marked norm counts for the mixed Frattini kernel of order thirty-two

Choose the least element in each square coset. In each marked swap
position the two square relations bound the coefficient by the common
kernel of the two norms.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

local notation "N" => EightTwoTwoKernel
local notation "Q₅" => RankFiveInversionBinaryQuotient

local instance : Fintype N := inferInstanceAs (Fintype (ZMod 8 × MixedSixteenPlane))
local instance : DecidableEq N := inferInstanceAs (DecidableEq (ZMod 8 × MixedSixteenPlane))

def eightTwoTwoSquareKey (z : N) : ℕ := z.toAdd.1.val + 8 * (z.toAdd.2 0).val + 16 * (z.toAdd.2 1).val

/-- A fixed square coefficient with least index in its norm coset. -/
def EightTwoTwoSquareRep (f : N → N) (s : N) : Prop :=
  f s = s ∧ ∀ c : N, eightTwoTwoSquareKey s ≤ eightTwoTwoSquareKey (c * f c * s)

instance (f : N → N) (s : N) : Decidable (EightTwoTwoSquareRep f s) := by
  unfold EightTwoTwoSquareRep
  infer_instance

/-- The difference of any two swap coefficients for the same squares
is killed by each of the two norms. -/
def EightTwoTwoSwapKernel (f g : N → N) (b : N) : Prop := b * f b = 1 ∧ b * g b = 1

instance (f g : N → N) (b : N) : Decidable (EightTwoTwoSwapKernel f g b) := by
  unfold EightTwoTwoSwapKernel
  infer_instance

private theorem exists_square_rep (α : MulAut N) (hα : α ^ 2 = 1)
    (a : N) (ha : α a = a) :
    ∃ c : center N, EightTwoTwoSquareRep α ((c : N) * α (c : N) * a) := by
  let C := Set.range (fun c : N => c * α c * a)
  obtain ⟨b, hb, hmin⟩ := Set.exists_min_image C eightTwoTwoSquareKey (Set.toFinite C)
    (Set.range_nonempty (fun c : N => c * α c * a))
  obtain ⟨c, rfl⟩ := hb
  refine ⟨⟨c, mem_center_iff.mpr (fun z => mul_comm z c)⟩, ?_, fun w => ?_⟩
  · have hs (z : N) : α (α z) = z := congrArg (fun v : MulAut N => v z) hα
    simp only [map_mul, hs, ha]
    ac_rfl
  · have h : w * α w * (c * α c * a) = (w * c) * α (w * c) * a := by
      rw [map_mul]
      ac_rfl
    rw [h]
    exact hmin _ ⟨w * c, rfl⟩

/-- The extension has a marked binary lift chart with the given actions. -/
def RankFiveEightTwoTwoMarkedChart (α : Fin 5 → MulAut N) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P Q₅) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧ ∀ i, S.conjAct (x i) = α i

/-- The concrete square and swap cardinalities give the class count for
every fixed marked action on the abelian kernel. -/
theorem gWith_rankFiveEightTwoTwo_markedChart_le (α : Fin 5 → MulAut N) :
    gWith (RankFiveEightTwoTwoMarkedChart α) 1024 ≤
      (∏ i : Fin 5, Nat.card {s : N // EightTwoTwoSquareRep (α i) s}) *
      (∏ p : ElementarySwapPosition (Fin 5),
        Nat.card {b : N // EightTwoTwoSwapKernel (α p.val.1) (α p.val.2) b}) := by
  refine gWith_abelian_norm_chart_le (Q := Q₅) _ _ α (fun i => {s | EightTwoTwoSquareRep (α i) s}) ?_
  rintro P _ ⟨S, x, hbij, hx⟩
  have hsq (i : Fin 5) : α i ^ 2 = 1 := by
    rw [← hx, S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
      ← map_pow, rankFiveInversionBinaryQuotient_square, map_one]
  have hrep (i : Fin 5) : ∃ y : P, S.rightHom y = S.rightHom (x i) ∧
      S.conjAct y = α i ∧ ∃ s : {s : N // EightTwoTwoSquareRep (α i) s},
        y ^ 2 = S.inl s.val :=
    exists_elementaryExtension_lift_with_normalized_square S (x i) (α i) (hx i)
      (rankFiveInversionBinaryQuotient_square (S.rightHom (x i))) _
      (fun a _ ha => exists_square_rep (α i) (hsq i) a ha)
  choose y hy hyact hysq using hrep
  exact ⟨S, y, elementaryExtensionWord_bijective_congr S x y hy hbij, hyact, hysq,
    fun _ _ => mul_comm _ _⟩

end Erdos1160

/--
info: 'Erdos1160.gWith_rankFiveEightTwoTwo_markedChart_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rankFiveEightTwoTwo_markedChart_le

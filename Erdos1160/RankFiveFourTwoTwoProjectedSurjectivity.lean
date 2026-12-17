module

public import Erdos1160.RankFiveMixedSixteenParityObstruction
import Erdos1160.ElementaryFrattiniSquareAction
import Erdos1160.SingleActiveExtension
import Mathlib.Data.Fin.Init
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Abel

/-!
# Surjectivity of the normalized projected action

A nonzero projected action confined to one binary functional would
force all squares to be killed by that invariant character. This
contradicts generation of the Frattini kernel by squares.
-/

@[expose] public section

open GroupExtension Subgroup Finset

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₅" => RankFiveInversionBinaryQuotient

local instance fourTwoTwoProjectedSurjFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance fourTwoTwoProjectedSurjDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

/-- A binary digit as an element of the field of order two. -/
def mixedNormalizedActionBit (a k : ℕ) : ZMod 2 := if a.testBit k then 1 else 0

/-- The two bottom coefficients of a binary matrix code. -/
def mixedNormalizedActionBottom (a : Fin 16) : Fin 4 := Fin.ofNat 4 (a.val / 4)

/-- The line coordinate of the elementary summand. -/
def mixedNormalizedLine (a : N₁₆) : ZMod 2 := a.toAdd.2 0

/-- The other coordinate of the elementary summand. -/
def mixedNormalizedOther (a : N₁₆) : ZMod 2 := a.toAdd.2 1

/-- Evaluate a reduced binary row on the parity and the other coordinate. -/
def mixedNormalizedRead (b : Fin 4) (a : N₁₆) : ZMod 2 :=
  mixedNormalizedActionBit b.val 0 * inversionSixteenParity a +
    mixedNormalizedActionBit b.val 1 * mixedNormalizedOther a

private def mixedNormalizedReadChar (b : Fin 4) : N₁₆ →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun a =>
        mixedNormalizedActionBit b.val 0 *
          ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a.1 +
        mixedNormalizedActionBit b.val 1 * a.2 1
      map_zero' := by simp
      map_add' := by
        intro a c
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, mul_add]
        abel }

private theorem mixedNormalizedRead_zero (a : N₁₆) : mixedNormalizedRead 0 a = 0 := by
  simp [mixedNormalizedRead, mixedNormalizedActionBit]

private theorem mixedNormalizedRead_nontrivial :
    ∀ b : Fin 4, b ≠ 0 → ∃ a : N₁₆, mixedNormalizedReadChar b a ≠ 1 := by
  decide +kernel

private theorem mixedNormalizedActionBottom_xor :
    ∀ a b : Fin 16, mixedNormalizedActionBottom (a ^^^ b) =
      mixedNormalizedActionBottom a ^^^ mixedNormalizedActionBottom b := by
  decide +kernel

private theorem binaryPair_subset_cases :
    ∀ B : Finset (Fin 4), (0 : Fin 4) ∈ B → (∀ a ∈ B, ∀ b ∈ B, a ^^^ b ∈ B) →
      (∃ b ∈ B, b ≠ 0) → B = Finset.univ ∨ ∃ b : Fin 4, b ≠ 0 ∧ B = {0, b} := by
  decide +kernel

private theorem mixed_projected_character_has_nontrivial_square {P : Type*}
    [Group P] [Finite P] (hp : IsPGroup 2 P) (S : GroupExtension N₁₆ P Q₅)
    (hΦ : S.inl.range = frattini P) (χ : N₁₆ →* Multiplicative (ZMod 2))
    (hχ : ∃ a, χ a ≠ 1) (hinv : ∀ x a, χ (S.conjAct x a) = χ a) :
    ∃ (x : P) (a : N₁₆), x ^ 2 = S.inl a ∧ χ a ≠ 1 := by
  by_contra! h
  let K := χ.ker.map S.inl
  let : K.Normal := ⟨fun _ hb x => by
    obtain ⟨a, ha, rfl⟩ := hb
    rw [← S.inl_conjAct_comm]
    apply Subgroup.mem_map_of_mem
    exact MonoidHom.mem_ker.mpr ((hinv x a).trans (MonoidHom.mem_ker.mp ha))⟩
  have hs (x : P) : x ^ 2 ∈ K := by
    have hx : x ^ 2 ∈ S.rightHom.ker := by
      rw [MonoidHom.mem_ker, map_pow, rankFiveInversionBinaryQuotient_square]
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hx)
    rw [← ha]
    exact Subgroup.mem_map_of_mem S.inl (MonoidHom.mem_ker.mpr (h x a ha.symm))
  have hle := frattini_le_normal_of_squares_mem hp K hs
  rw [← hΦ] at hle
  obtain ⟨a, ha⟩ := hχ
  obtain ⟨b, hb, hba⟩ := hle (show S.inl a ∈ S.inl.range from ⟨a, rfl⟩)
  exact ha (S.inl_injective hba ▸ MonoidHom.mem_ker.mp hb)

/-- The action codes realized by a normalized Frattini extension. -/
noncomputable def mixedNormalizedActionSet {P : Type*} [Group P]
    (S : GroupExtension N₁₆ P Q₅) (α : Fin 16 → MulAut N₁₆) : Finset (Fin 16) :=
  open Classical in Finset.univ.filter fun i => ∃ x : P, S.conjAct x = α i

theorem mem_mixedNormalizedActionSet {P : Type*} [Group P]
    (S : GroupExtension N₁₆ P Q₅) (α : Fin 16 → MulAut N₁₆) (i : Fin 16) :
    i ∈ mixedNormalizedActionSet S α ↔ ∃ x : P, S.conjAct x = α i := by
  classical
  simp [mixedNormalizedActionSet]

/-- If the projected action is nonzero, the two bottom coefficients are
both available in the normalized action image. -/
theorem mixed_normalized_action_bottom_surjective {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension N₁₆ P Q₅) (hΦ : S.inl.range = frattini P)
    (α : Fin 16 → MulAut N₁₆) (hzero : α 0 = 1)
    (hmul : ∀ i j, α (i ^^^ j) = α i * α j)
    (hcover : ∀ x : P, ∃ i, S.conjAct x = α i)
    (hnonzero : ∃ i ∈ mixedNormalizedActionSet S α, mixedNormalizedActionBottom i ≠ 0)
    (hline : ∀ i a, mixedNormalizedLine (α i a) =
      mixedNormalizedLine a + mixedNormalizedRead (mixedNormalizedActionBottom i) a)
    (hparity : ∀ i a, inversionSixteenParity (α i a) = inversionSixteenParity a)
    (hother : ∀ i a, mixedNormalizedOther (α i a) = mixedNormalizedOther a) :
    (mixedNormalizedActionSet S α).image mixedNormalizedActionBottom = Finset.univ := by
  let H := mixedNormalizedActionSet S α
  let B := H.image mixedNormalizedActionBottom
  have hH (i : Fin 16) : i ∈ H ↔ ∃ x : P, S.conjAct x = α i :=
    mem_mixedNormalizedActionSet S α i
  have h0 : (0 : Fin 4) ∈ B := by
    apply Finset.mem_image.mpr
    refine ⟨0, (hH 0).mpr ⟨1, ?_⟩, rfl⟩
    rw [map_one, hzero]
  have hclosed (a : Fin 4) (ha : a ∈ B) (b : Fin 4) (hb : b ∈ B) : a ^^^ b ∈ B := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x, hx⟩ := (hH i).mp hi
    obtain ⟨y, hy⟩ := (hH j).mp hj
    refine Finset.mem_image.mpr ⟨i ^^^ j, (hH _).mpr ⟨x * y, ?_⟩, mixedNormalizedActionBottom_xor i j⟩
    rw [map_mul, hx, hy, hmul]
  obtain ⟨iY, hiY, hiYne⟩ := hnonzero
  have hnonempty : ∃ b ∈ B, b ≠ 0 := ⟨_, Finset.mem_image_of_mem _ hiY, hiYne⟩
  rcases binaryPair_subset_cases B h0 hclosed hnonempty with hfull | ⟨b, hb, hB⟩
  · exact hfull
  · exfalso
    have hBinvar (x : P) (a : N₁₆) : mixedNormalizedReadChar b (S.conjAct x a) =
        mixedNormalizedReadChar b a := by
      obtain ⟨i, hi⟩ := hcover x
      rw [hi]
      apply Multiplicative.toAdd.injective
      change mixedNormalizedRead b (α i a) = mixedNormalizedRead b a
      simp only [mixedNormalizedRead, hparity, hother]
    obtain ⟨x, a, ha, hχa⟩ := mixed_projected_character_has_nontrivial_square
      hp S hΦ (mixedNormalizedReadChar b) (mixedNormalizedRead_nontrivial b hb) hBinvar
    have hreadA : mixedNormalizedRead b a ≠ 0 := by
      intro h
      exact hχa (Multiplicative.toAdd.injective h)
    obtain ⟨iX, hiX⟩ := hcover x
    have hiX0 : mixedNormalizedActionBottom iX = 0 := by
      have hm := Finset.mem_image_of_mem mixedNormalizedActionBottom ((hH iX).mpr ⟨x, hiX⟩)
      change mixedNormalizedActionBottom iX ∈ B at hm
      rw [hB, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hz | he
      · exact hz
      · have hfix := congrArg mixedNormalizedLine (fixed_square_of_active_lift S x a ha)
        rw [hiX, hline, he] at hfix
        exact (hreadA (add_eq_left.mp hfix)).elim
    obtain ⟨y, hy⟩ := (hH iY).mp hiY
    have hiYb : mixedNormalizedActionBottom iY = b := by
      have hm := Finset.mem_image_of_mem mixedNormalizedActionBottom hiY
      change mixedNormalizedActionBottom iY ∈ B at hm
      rw [hB, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hiYne
    obtain ⟨c, hc⟩ := extension_square_norm_deviation S x y a ha
    have hh := congrArg mixedNormalizedLine hc
    change mixedNormalizedLine (S.conjAct y a) + -mixedNormalizedLine a =
      mixedNormalizedLine c + mixedNormalizedLine (S.conjAct x c) at hh
    rw [hy, hiX, hline, hline, hiYb, hiX0, mixedNormalizedRead_zero, add_zero,
      CharTwo.add_self_eq_zero] at hh
    have he : mixedNormalizedLine a + mixedNormalizedRead b a + -mixedNormalizedLine a =
        mixedNormalizedRead b a := by abel
    exact hreadA (he.symm.trans hh)

end Erdos1160

/-- info: 'Erdos1160.mixed_normalized_action_bottom_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_normalized_action_bottom_surjective

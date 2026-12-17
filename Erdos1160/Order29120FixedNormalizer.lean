module

public import Erdos1160.CentralPrimeSubgroup
import Erdos1160.Order12960MaximalThreeKernel
import Mathlib.GroupTheory.GroupAction.FixedPoints

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.SeedFifteen

variable {R : Type*} [Group R] [Finite R]

/-- The four common fixed points of a seven-group acting on a group of order
32 form a normal subgroup. -/
theorem normal_fixed_four_of_card_thirty_two (hR : Nat.card R = 32)
    (A : Subgroup (MulAut R)) (hA : IsPGroup 7 A)
    (hF : Nat.card (FixedPoints.subgroup A R) = 4) :
    (FixedPoints.subgroup A R).Normal := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let F := FixedPoints.subgroup A R
  let N := normalizer (F : Set R)
  have hFN : F ≤ N := F.le_normalizer
  have hs (a : A) (x : R) (hx : x ∈ N) : (a : MulAut R) x ∈ N := by
    have he : F.map (a : MulAut R).toMonoidHom = F := by
      apply le_antisymm
      · rintro _ ⟨y, hy, rfl⟩
        change (a : MulAut R) y ∈ F
        rw [show (a : MulAut R) y = y from hy a]
        exact hy
      · intro y hy
        exact ⟨y, hy, hy a⟩
    have hn := map_equiv_normalizer_eq F (a : MulAut R)
    rw [he] at hn
    apply hn.le
    exact mem_map_of_mem (a : MulAut R).toMonoidHom hx
  let V : SubMulAction A R := ⟨N, fun a x hx => hs a x hx⟩
  let e : fixedPoints A V ≃ F := {
    toFun x := ⟨x.val.val, fun b => congrArg Subtype.val (x.property b)⟩
    invFun x := ⟨⟨x.val, hFN x.property⟩, fun b => Subtype.ext (x.property b)⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have hm := hA.card_modEq_card_fixedPoints V
  rw [Nat.card_congr e] at hm
  change Nat.card N ≡ Nat.card F [MOD 7] at hm
  change Nat.card F = 4 at hF
  rw [hF] at hm
  let : Group.IsNilpotent R := (IsPGroup.of_card (p := 2) (n := 5) hR).isNilpotent
  have hproper : F < ⊤ := lt_top_iff_ne_top.mpr (by
    intro h
    rw [h, card_top, hR] at hF
    contradiction)
  have hlt : Nat.card F < Nat.card N :=
    card_lt_of_lt (Group.normalizerCondition_of_isNilpotent F hproper)
  rw [hF] at hlt
  have htest : ∀ d ∈ (32 : ℕ).divisors, 4 < d → d ≡ 4 [MOD 7] → d = 32 := by decide
  have he := htest _ (Nat.mem_divisors.mpr ⟨hR ▸ N.card_subgroup_dvd_card, by decide⟩) hlt hm
  exact normalizer_eq_top_iff.mp (N.eq_top_of_card_eq (he.trans hR.symm))

end Erdos1160.SeedFifteen

module

public import Erdos1160.OddTwentyOneCoreQuotientCover
public import Erdos1160.OddTwentyOneHallActionCount
public import Erdos1160.RelativeSylowExtensionCover
public import Erdos1160.RelativeSylowGeneratorCount

import Erdos1160.DihedralBinaryKernelCount
import Mathlib.Tactic.Ring

/-!
# Counting lower-rank binary core extensions at odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

/-- A lower-rank binary kernel has order `2 ^ r` and generating rank
at most five sixths of `r`. -/
def OddTwentyOneLowRankCoreExtension (r : ℕ) (Q : FiniteGrp.{0}) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ r ∧ 6 * Group.rank N ≤ 5 * r ∧
    Nonempty (GroupExtension N E Q)

/-- Counting over the full Sylow two group leaves only its quotient map,
the Hall action, and the transitions along the binary generators. -/
theorem gWith_odd_twenty_one_low_rank_core_fixed_quotient_le
    (r u : ℕ) (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 2 ^ u * 21) :
    gWith (OddTwentyOneLowRankCoreExtension r Q) (2 ^ (r + u) * 21) ≤
      g (2 ^ (r + u)) * 2 ^ (u * (r + u) + 5 * r * r / 6 + 2 * r + 21 * u * r) := by
  classical
  obtain ⟨T, H, hT, hH, hTH⟩ := exists_sylow_hall_complement_of_odd_twenty_one hQ
  let n := 2 ^ (r + u) * 21
  let A (P : FiniteGrp.{0}) (f : P →* T) :=
    Nat.card f.ker = 2 ^ r ∧ 6 * Group.rank f.ker ≤ 5 * r
  let D (P E : FiniteGrp.{0}) :=
    ∃ f : P →* T, Function.Surjective f ∧ A P f ∧ Nonempty (RelativeSylowExtension T H f E)
  have hC : gWith (OddTwentyOneLowRankCoreExtension r Q) n ≤
      gWith (fun E => ∃ P : FiniteGrp.{0}, Nat.card P = 2 ^ (r + u) ∧ D P E) n := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro E ⟨hE, N, hN, hNr, ⟨S⟩⟩
    let eN : N ≃* S.rightHom.ker := (MonoidHom.ofInjective S.inl_injective).trans
      (MulEquiv.subgroupCongr S.range_inl_eq_ker_rightHom)
    have hker : Nat.card S.rightHom.ker = 2 ^ r :=
      (Nat.card_congr eN.symm.toEquiv).trans hN
    have hcop : (Nat.card S.rightHom.ker).Coprime (Nat.card H) := by
      rw [hker, hH]
      exact (by decide : Nat.Coprime 2 21).pow_left r
    obtain ⟨f, hf, ⟨e⟩, hd⟩ :=
      exists_relativeSylowExtension_of_coprime S.rightHom S.rightHom_surjective T H hcop
    let eK := e.trans eN.symm
    have hfK : Nat.card f.ker = 2 ^ r := (Nat.card_congr eK.toEquiv).trans hN
    have hP := Subgroup.card_ker_mul_card_range f
    rw [hfK, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top, hT, ← pow_add] at hP
    have hr : 6 * Group.rank f.ker ≤ 5 * r := by
      rw [Group.rank_congr eK]
      exact hNr
    exact ⟨hE, FiniteGrp.of (T.comap S.rightHom), hP.symm, f, hf, ⟨hfK, hr⟩, hd⟩
  let w := 5 * r * r / 6 + 2 * r + 21 * u * r
  have hbound : gWith (fun E => ∃ P : FiniteGrp.{0}, Nat.card P = 2 ^ (r + u) ∧ D P E) n ≤
      g (2 ^ (r + u)) * (2 ^ (u * (r + u)) * 2 ^ w) := by
    apply gWith_by_kernel_le D
    · rintro P P' E e ⟨f, hf, ⟨hfK, hfr⟩, ⟨d⟩⟩
      let eK := RelativeSylowExtension.changeLeftKer (f := f) e
      refine ⟨f.comp e.toMonoidHom, hf.comp e.surjective,
        ⟨(Nat.card_congr eK.toEquiv).trans hfK, ?_⟩, ⟨d.changeLeft e⟩⟩
      rw [Group.rank_congr eK]
      exact hfr
    · intro P hP
      have hchart := gWith_relativeSylowExtension_le_of_fibers (T := T) (H := H) (A P) n (2 ^ w)
        (by
          intro f hf hfA
          obtain ⟨hfK, hfr⟩ := hfA
          have hc := gWith_relativeSylowExtension_oddTwentyOne_le T H f hf hTH hT hH n
          have hAct := card_actions_binary_of_card_twenty_one_le hH hfK
          have hlow : r * Group.rank f.ker ≤ 5 * r * r / 6 := by
            apply (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr
            calc
              _ = r * (6 * Group.rank f.ker) := by ring
              _ ≤ r * (5 * r) := Nat.mul_le_mul_left _ hfr
              _ = _ := by ring
          rw [hfK] at hc
          apply hc.trans
          calc
            _ ≤ 2 ^ (r * Group.rank f.ker + 2 * r) * (2 ^ r) ^ (21 * u) :=
              Nat.mul_le_mul_right _ hAct
            _ ≤ 2 ^ (5 * r * r / 6 + 2 * r) * (2 ^ r) ^ (21 * u) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hlow _))
            _ = _ := by
              rw [← pow_mul, ← pow_add]
              congr 1
              unfold w
              ring)
      rw [hT, ← pow_mul] at hchart
      apply hchart.trans
      exact Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (rank_le_of_card_two_pow P hP)))
  apply hC.trans
  apply hbound.trans
  rw [← pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  unfold w
  omega

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_twenty_one_low_rank_core_fixed_quotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_twenty_one_low_rank_core_fixed_quotient_le

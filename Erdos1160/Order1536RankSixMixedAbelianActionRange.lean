module

public import Erdos1160.MixedAbelianEightAutomorphisms
public import Erdos1160.RankSixElementaryCyclicAction
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import Erdos1160.FrattiniQuotientStructure

/-!
# Action range of a mixed abelian Frattini subgroup

An automorphism that adds the first-coordinate parity to the second
coordinate forces every square to have even first coordinate. The
Frattini subgroup then lies in the kernel of that parity, a contradiction.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

local instance : Fintype MixedAbelianKernelEight := inferInstanceAs (Fintype (ZMod 4 × ZMod 2))
local instance : DecidableEq MixedAbelianKernelEight := inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

private def mixedAbelianEightParity : MixedAbelianKernelEight →* Multiplicative (ZMod 2) :=
  ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.comp
    (AddMonoidHom.fst (ZMod 4) (ZMod 2))).toMultiplicative

private theorem mixedAbelianEightAut_zero : mixedAbelianEightAut 0 = 1 := by
  apply MulEquiv.ext
  intro z
  exact (by decide +kernel : ∀ a : MixedAbelianKernelEight, mixedAbelianMap 0 a = a) z

private theorem mixedAbelianEightParity_mul_unit :
    ∀ (i : Fin 8) (a : MixedAbelianKernelEight),
      mixedAbelianEightParity (mixedAbelianMap i a) = mixedAbelianEightParity a := by
  decide +kernel

private theorem mixedAbelianEight_fixed_by_commuting_involution_even :
    ∀ (j i : Fin 8) (a : MixedAbelianKernelEight), (j = 1 ∨ j = 5) → i ≠ 0 →
      (∀ z, mixedAbelianMap i (mixedAbelianMap i z) = z) →
      (∀ z, mixedAbelianMap i (mixedAbelianMap j z) = mixedAbelianMap j (mixedAbelianMap i z)) →
      mixedAbelianMap i a = a → mixedAbelianEightParity a = 1 := by
  decide +kernel

private theorem mixedAbelianEight_active_pair_even :
    ∀ (j : Fin 8) (a b : MixedAbelianKernelEight), (j = 1 ∨ j = 5) →
      mixedAbelianMap j a * a⁻¹ * b ^ 2 = 1 → mixedAbelianEightParity a = 1 := by
  decide +kernel

private theorem mixedAbelianEight_extension_lift_square {P : Type*} [Group P]
    (S : GroupExtension MixedAbelianKernelEight P RankSixBinaryQuotient) (y : P) :
    ∃ a : MixedAbelianKernelEight, y ^ 2 = S.inl a := by
  have hy : y ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (rankSixBinaryQuotient_square (S.rightHom y)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hy)
  exact ⟨a, ha.symm⟩

private theorem mixedAbelianEight_extension_passive_swap {P : Type*} [Group P]
    (S : GroupExtension MixedAbelianKernelEight P RankSixBinaryQuotient) (x y : P) :
    ∃ b : MixedAbelianKernelEight, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem mixedAbelianEight_no_odd_to_second {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelEight P RankSixBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (x : P) (j : Fin 8) (hj : j = 1 ∨ j = 5) :
    S.conjAct x ≠ mixedAbelianEightAut j := by
  intro hx
  let K := mixedAbelianEightParity.ker.map S.inl
  let : K.Normal := ⟨fun _ hz y => by
    obtain ⟨b, hb, rfl⟩ := hz
    obtain ⟨i, hi⟩ := mixedAbelianEightAut_surjective (S.conjAct y)
    rw [← S.inl_conjAct_comm]
    apply mem_map_of_mem
    change mixedAbelianEightParity b = 1 at hb
    change mixedAbelianEightParity (S.conjAct y b) = 1
    rw [← hi]
    exact (mixedAbelianEightParity_mul_unit i b).trans hb⟩
  have hsquare (y : P) : y ^ 2 ∈ K := by
    obtain ⟨a, ha⟩ := mixedAbelianEight_extension_lift_square S y
    rw [ha]
    apply mem_map_of_mem
    rw [MonoidHom.mem_ker]
    by_cases ht : S.conjAct y = 1
    · obtain ⟨b, hb⟩ := mixedAbelianEight_extension_passive_swap S x y
      have hpair := activePairRelation_of_lifts S x y _ hx ht a b ha hb
      exact mixedAbelianEight_active_pair_even j a b hj hpair
    · obtain ⟨i, hi⟩ := mixedAbelianEightAut_surjective (S.conjAct y)
      have hi₀ : i ≠ 0 := fun h => ht (hi.symm.trans (h.symm ▸ mixedAbelianEightAut_zero))
      have h2 : (S.conjAct y) ^ 2 = 1 := by
        rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
          ← map_pow, rankSixBinaryQuotient_square, map_one]
      have h2' (z : MixedAbelianKernelEight) : mixedAbelianMap i (mixedAbelianMap i z) = z :=
        congrArg (fun e : MulAut MixedAbelianKernelEight => e z) (hi ▸ h2)
      have hcomm : Commute (S.conjAct y) (S.conjAct x) := by
        simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
        exact (Commute.all _ _).map S.quotientActionOfCommKernel
      rw [← hi, hx] at hcomm
      have hc' (z : MixedAbelianKernelEight) :
          mixedAbelianMap i (mixedAbelianMap j z) = mixedAbelianMap j (mixedAbelianMap i z) :=
        congrArg (fun e : MulAut MixedAbelianKernelEight => e z) hcomm.eq
      have hfix := fixed_square_of_active_lift S y a ha
      rw [← hi] at hfix
      exact mixedAbelianEight_fixed_by_commuting_involution_even j i a hj hi₀ h2' hc' hfix
  let q := QuotientGroup.mk' K
  have hq (z : P ⧸ K) : z ^ 2 = 1 := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (y ^ 2)).mpr (hsquare y)
  have hinv (z : P ⧸ K) : z⁻¹ = z :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hq z)
  have hcomm (y z : P) : q y * q z = q z * q y := by
    calc
      q y * q z = (q y * q z)⁻¹ := (hinv _).symm
      _ = (q z)⁻¹ * (q y)⁻¹ := mul_inv_rev _ _
      _ = q z * q y := by rw [hinv, hinv]
  have hFrattini := exponentTwoLayer_top_le_ker q hcomm (fun y => hq (q y))
  rw [exponentTwoLayer_top_eq_frattini hp, show q.ker = K from QuotientGroup.ker_mk' K] at hFrattini
  let a : MixedAbelianKernelEight := Multiplicative.ofAdd (1, 0)
  have haΦ : S.inl a ∈ frattini P :=
    hS ▸ S.range_inl_eq_ker_rightHom ▸ ⟨a, rfl⟩
  obtain ⟨b, hb, hba⟩ := hFrattini haΦ
  have he : b = a := S.inl_injective hba
  exact (by decide +kernel : mixedAbelianEightParity a ≠ 1) (he ▸ MonoidHom.mem_ker.mp hb)

/-- The mixed abelian Frattini kernel admits only the four automorphisms
that act trivially on the second coordinate. -/
theorem mixed_abelian_frattini_rank_six_action_indices {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelEight P RankSixBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (x : P) :
    ∃ i : Fin 8, (i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6) ∧ S.conjAct x = mixedAbelianEightAut i := by
  have h2 : (S.conjAct x) ^ 2 = 1 := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
      ← map_pow, rankSixBinaryQuotient_square, map_one]
  obtain ⟨i, hi⟩ := mixedAbelianEightAut_surjective (S.conjAct x)
  have h2' (z : MixedAbelianKernelEight) : mixedAbelianMap i (mixedAbelianMap i z) = z :=
    congrArg (fun e : MulAut MixedAbelianKernelEight => e z) (hi ▸ h2)
  have hex : ¬ (i = 1 ∨ i = 5) := fun hj =>
    mixedAbelianEight_no_odd_to_second hp S hS x i hj hi.symm
  have htable : ∀ i : Fin 8, ¬ (i = 1 ∨ i = 5) →
      (∀ z, mixedAbelianMap i (mixedAbelianMap i z) = z) →
      i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 := by
    decide +kernel
  exact ⟨i, htable i hex h2', hi.symm⟩

end Erdos1160

/-- info: 'Erdos1160.mixed_abelian_frattini_rank_six_action_indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_abelian_frattini_rank_six_action_indices

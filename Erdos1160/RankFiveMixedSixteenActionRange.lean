module

public import Erdos1160.RankFiveMixedSixteenAutomorphisms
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

/-- The binary Frattini quotient of rank five. -/
abbrev RankFiveMixedBinaryQuotient := Multiplicative (Fin 5 → ZMod 2)

theorem rankFiveMixedBinaryQuotient_square (q : RankFiveMixedBinaryQuotient) : q ^ 2 = 1 := by
  rw [pow_two]
  apply Multiplicative.toAdd.injective
  funext i
  change q.toAdd i + q.toAdd i = 0
  exact (by decide +kernel : ∀ a : ZMod 2, a + a = 0) (q.toAdd i)

local instance mixedSixteenActionFintype : Fintype MixedAbelianKernelSixteen := inferInstanceAs (Fintype (ZMod 8 × ZMod 2))
local instance mixedSixteenActionDecidableEq : DecidableEq MixedAbelianKernelSixteen := inferInstanceAs (DecidableEq (ZMod 8 × ZMod 2))

private def mixedSixteenParity : MixedAbelianKernelSixteen →* Multiplicative (ZMod 2) :=
  ((ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).toAddMonoidHom.comp
    (AddMonoidHom.fst (ZMod 8) (ZMod 2))).toMultiplicative

private theorem mixedSixteenParity_mul_unit :
    ∀ (i : Fin 16) (a : MixedAbelianKernelSixteen),
      mixedSixteenParity (mixedSixteenMap i a) = mixedSixteenParity a := by
  decide +kernel

private theorem mixedSixteen_fixed_by_commuting_involution_even :
    ∀ (j i : Fin 16) (a : MixedAbelianKernelSixteen), (j.val % 2 = 1) → i ≠ 0 →
      (∀ z, mixedSixteenMap i (mixedSixteenMap i z) = z) →
      (∀ z, mixedSixteenMap i (mixedSixteenMap j z) = mixedSixteenMap j (mixedSixteenMap i z)) →
      mixedSixteenMap i a = a → mixedSixteenParity a = 1 := by
  decide +kernel

private theorem mixedSixteen_active_pair_even :
    ∀ (j : Fin 16) (a b : MixedAbelianKernelSixteen), (j.val % 2 = 1) →
      mixedSixteenMap j a * a⁻¹ * b ^ 2 = 1 → mixedSixteenParity a = 1 := by
  decide +kernel

private theorem mixedSixteen_extension_lift_square {P : Type*} [Group P]
    (S : GroupExtension MixedAbelianKernelSixteen P RankFiveMixedBinaryQuotient) (y : P) :
    ∃ a : MixedAbelianKernelSixteen, y ^ 2 = S.inl a := by
  have hy : y ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (rankFiveMixedBinaryQuotient_square (S.rightHom y)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hy)
  exact ⟨a, ha.symm⟩

private theorem mixedSixteen_extension_passive_swap {P : Type*} [Group P]
    (S : GroupExtension MixedAbelianKernelSixteen P RankFiveMixedBinaryQuotient) (x y : P) :
    ∃ b : MixedAbelianKernelSixteen, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem mixedSixteen_no_odd_to_second {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelSixteen P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (x : P) (j : Fin 16) (hj : j.val % 2 = 1) :
    S.conjAct x ≠ mixedSixteenAut j := by
  intro hx
  let K := mixedSixteenParity.ker.map S.inl
  let : K.Normal := ⟨fun _ hz y => by
    obtain ⟨b, hb, rfl⟩ := hz
    obtain ⟨i, hi⟩ := mixedSixteenAut_surjective (S.conjAct y)
    rw [← S.inl_conjAct_comm]
    apply mem_map_of_mem
    change mixedSixteenParity b = 1 at hb
    change mixedSixteenParity (S.conjAct y b) = 1
    rw [← hi]
    exact (mixedSixteenParity_mul_unit i b).trans hb⟩
  have hsquare (y : P) : y ^ 2 ∈ K := by
    obtain ⟨a, ha⟩ := mixedSixteen_extension_lift_square S y
    rw [ha]
    apply mem_map_of_mem
    rw [MonoidHom.mem_ker]
    by_cases ht : S.conjAct y = 1
    · obtain ⟨b, hb⟩ := mixedSixteen_extension_passive_swap S x y
      have hpair := activePairRelation_of_lifts S x y _ hx ht a b ha hb
      exact mixedSixteen_active_pair_even j a b hj hpair
    · obtain ⟨i, hi⟩ := mixedSixteenAut_surjective (S.conjAct y)
      have hi₀ : i ≠ 0 := fun h => ht (hi.symm.trans (h.symm ▸ mixedSixteenAut_zero))
      have h2 : (S.conjAct y) ^ 2 = 1 := by
        rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
          ← map_pow, rankFiveMixedBinaryQuotient_square, map_one]
      have h2' (z : MixedAbelianKernelSixteen) : mixedSixteenMap i (mixedSixteenMap i z) = z :=
        congrArg (fun e : MulAut MixedAbelianKernelSixteen => e z) (hi ▸ h2)
      have hcomm : Commute (S.conjAct y) (S.conjAct x) := by
        simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
        exact (Commute.all _ _).map S.quotientActionOfCommKernel
      rw [← hi, hx] at hcomm
      have hc' (z : MixedAbelianKernelSixteen) :
          mixedSixteenMap i (mixedSixteenMap j z) = mixedSixteenMap j (mixedSixteenMap i z) :=
        congrArg (fun e : MulAut MixedAbelianKernelSixteen => e z) hcomm.eq
      have hfix := fixed_square_of_active_lift S y a ha
      rw [← hi] at hfix
      exact mixedSixteen_fixed_by_commuting_involution_even j i a hj hi₀ h2' hc' hfix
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
  let a : MixedAbelianKernelSixteen := Multiplicative.ofAdd (1, 0)
  have haΦ : S.inl a ∈ frattini P :=
    hS ▸ S.range_inl_eq_ker_rightHom ▸ ⟨a, rfl⟩
  obtain ⟨b, hb, hba⟩ := hFrattini haΦ
  have he : b = a := S.inl_injective hba
  exact (by decide +kernel : mixedSixteenParity a ≠ 1) (he ▸ MonoidHom.mem_ker.mp hb)

/-- The mixed abelian Frattini kernel admits only automorphisms
that act trivially on the second coordinate. -/
theorem mixed_sixteen_frattini_rank_five_action_indices {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelSixteen P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (x : P) :
    ∃ i : Fin 16, i.val % 2 = 0 ∧ S.conjAct x = mixedSixteenAut i := by
  obtain ⟨i, hi⟩ := mixedSixteenAut_surjective (S.conjAct x)
  have hex : ¬ (i.val % 2 = 1) := fun hj =>
    mixedSixteen_no_odd_to_second hp S hS x i hj hi.symm
  exact ⟨i, by omega, hi.symm⟩

end Erdos1160

/-- info: 'Erdos1160.mixed_sixteen_frattini_rank_five_action_indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_sixteen_frattini_rank_five_action_indices

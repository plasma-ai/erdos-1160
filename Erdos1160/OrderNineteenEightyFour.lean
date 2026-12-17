module

public import Erdos1160.PrimeThreeModFourDihedral
public import Erdos1160.RegularPrimeAutomorphismInversion

import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.OrderSixtyFourCount
import Erdos1160.PrimeDihedralChart
import Erdos1160.PrimeDihedralLifts
import Mathlib.Tactic.Group

/-!
# Groups of order 1984

The nonnormal Sylow-two case has a binary kernel of order 32 and a
dihedral quotient of order 62. Its rotation cannot act nontrivially on
the kernel, so its lifted rotation subgroup is normal.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem normal_rotation_of_trivial_action
    {N E : Type*} [Group N] [Group E] {p : ℕ} [NeZero p]
    {S : GroupExtension N E (DihedralGroup p)} (d : S.DihedralPrimeLifts)
    (h : S.conjAct d.rotation = 1) : (Subgroup.zpowers d.rotation).Normal := by
  let R := Subgroup.zpowers d.rotation
  let M := Subgroup.normalizer (R : Set E)
  have hrot : d.rotation ∈ M := Subgroup.le_normalizer (Subgroup.mem_zpowers _)
  have href : d.reflection ∈ M := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change R.map (MulAut.conj d.reflection).toMonoidHom = R
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (d.reflection * d.rotation * d.reflection⁻¹) = R
    rw [d.conjugation, Subgroup.zpowers_inv]
  have hinl (n : N) : S.inl n ∈ M := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change R.map (MulAut.conj (S.inl n)).toMonoidHom = R
    have hc := S.inl_conjAct_comm (e := d.rotation) (n := n)
    rw [h] at hc
    change S.inl n = d.rotation * S.inl n * d.rotation⁻¹ at hc
    have he : S.inl n * d.rotation * (S.inl n)⁻¹ = d.rotation := by
      calc
        _ = (d.rotation * S.inl n * d.rotation⁻¹) * d.rotation * (S.inl n)⁻¹ := by
          rw [← hc]
        _ = _ := by group
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (S.inl n * d.rotation * (S.inl n)⁻¹) = R
    rw [he]
  apply Subgroup.normalizer_eq_top_iff.mp
  change M = ⊤
  refine eq_top_iff.mpr fun e _ => ?_
  obtain ⟨⟨n, q⟩, rfl⟩ := d.toSection.coordinateEquiv.surjective e
  change S.inl n * d.toSection q ∈ M
  apply M.mul_mem (hinl n)
  rcases q with i | i
  · exact M.pow_mem hrot i.val
  · exact M.mul_mem href (M.pow_mem hrot i.val)

private theorem has_normal_sylow_thirty_one_of_nonnormal_two (G : FiniteGrp.{0})
    (hG : Nat.card G = 1984) (hTwo : ¬ HasNormalSylowTwo G) : HasNormalPrime 31 G := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨N, hN, ⟨S⟩⟩ :=
    extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two
      (p := 31) (a := 6) G hG (by decide) hTwo
  obtain ⟨r, s, hr, hs, hp, hc⟩ := prime_dihedral_lifts (p := 31) (a := 6)
    (by decide) S.rightHom S.rightHom_surjective hG
  let d : S.DihedralPrimeLifts := ⟨r, s, hr, hs, hp, hc⟩
  have hrot : S.conjAct r = 1 := by
    by_contra hn
    have ht : orderOf (S.conjAct r) = 31 := orderOf_eq_prime
      (by rw [← map_pow, hp, map_one]) hn
    have hconj : MulAut.conj (S.conjAct s) (S.conjAct r) = (S.conjAct r)⁻¹ := by
      rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, hc, map_inv]
    exact no_regular_prime_automorphism_inversion (p := 31) hN
      (by rw [hN]; decide) (by decide) ht hconj
  have hR : orderOf r = 31 := by
    apply orderOf_eq_prime hp
    intro he
    have h := congrArg S.rightHom he
    rw [hr, map_one, DihedralGroup.one_def] at h
    exact (by decide : (1 : ZMod 31) ≠ 0) (DihedralGroup.r.inj h)
  exact ⟨Subgroup.zpowers r, normal_rotation_of_trivial_action d hrot,
    (Nat.card_zpowers r).trans hR⟩

private theorem thirty_one_sq_not_dvd_card_mulAut_order_sixty_four
    {P : Type*} [Group P] [Finite P] (hP : Nat.card P = 64) :
    ¬ 31 ^ 2 ∣ Nat.card (MulAut P) := by
  intro h
  have hdiv := odd_prime_pow_dvd_glCard_of_dvd_mulAut (IsPGroup.of_card (n := 6) hP)
    (by decide : Nat.Prime 31) (by decide) h
  have hrank := rank_le_of_card_two_pow P (a := 6) hP
  generalize hr : Group.rank P = d at hdiv hrank
  interval_cases d <;> exact (by decide +kernel : ¬ _ ∣ _) hdiv

private theorem normal_sylow_two_nineteen_eighty_four_le :
    gWith HasNormalSylowTwo 1984 ≤ 2 * g 64 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply normal_sylow_two_prime_classes_le_of_representatives 31 6 2 (by decide)
  intro P hP
  let C := Multiplicative (ZMod 31)
  have hC : Nat.card C = 31 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives hC
    (thirty_one_sq_not_dvd_card_mulAut_order_sixty_four hP)
  exact ⟨Bool, inferInstance, (fun b => if b then ψ else 1), by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool], hψ⟩

/-- There are at most 70488 isomorphism classes of groups of order 1984. -/
theorem g_order1984_le : g 1984 ≤ 70488 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let A := classesWith (HasNormalPrime 31) 1984
  let B := classesWith HasNormalSylowTwo 1984
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1984} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hTwo : HasNormalSylowTwo G
    · exact Or.inr ⟨G, ⟨hG, hTwo⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, has_normal_sylow_thirty_one_of_nonnormal_two G hG hTwo⟩, rfl⟩
  have h31 : A.ncard ≤ 64 * g 64 := normal_prime_classes_le 31 64 (by decide)
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    _ ≤ 64 * g 64 + 2 * g 64 :=
      Nat.add_le_add h31 normal_sylow_two_nineteen_eighty_four_le
    _ ≤ _ := by have h := g_sixty_four_le_1068; omega

/-- info: 'Erdos1160.g_order1984_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_order1984_le

end Erdos1160

module

public import Erdos1160.CentralizerKernelBound
public import Erdos1160.FrattiniImageSylowThree
public import Erdos1160.MixedDihedralRotationCount

@[expose] public section

namespace Erdos1160

/-- An explicit fixed-kernel mixed-dihedral bound retaining generator rank and
the actual order of the Frattini image. -/
theorem gWith_nontrivial_dihedral_rotation_rank_le (N : Type) [Group N] [Finite N]
    {n : ℕ} (hN : Nat.card N = 2 ^ n) [Fact (Nat.Prime 3)] :
    let d := Group.rank N
    gWith (HasNontrivialDihedralRotation N) (Nat.card N * 6) ≤
      ((3 ^ (d / 2 + (d / 2).factorial.factorization 3) - 1) / 2) *
        ((Nat.card (frattiniQuotientMulAut N).range * 2 ^ (d * (n - d))) * 2 ^ (n - 2)) := by
  let d := Group.rank N
  let hP : IsPGroup 2 N := IsPGroup.of_card hN
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hQ : Nat.card (N ⧸ frattini N) = 2 ^ d := card_frattini_quotient_two_pow_rank hP
  have hrank : d ≤ n := by
    have h := (frattini N).card_quotient_dvd_card
    rw [hQ, hN] at h
    exact (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp h
  have hfrat : Nat.card (frattini N) = 2 ^ (n - d) := by
    have h := (frattini N).card_eq_card_quotient_mul_card_subgroup
    rw [hN, hQ] at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d)
    rw [← h, ← pow_add, Nat.add_sub_of_le hrank]
  have hker := card_ker_frattiniQuotientMulAut_dvd N
  change Nat.card (frattiniQuotientMulAut N).ker ∣ Nat.card (frattini N) ^ d at hker
  rw [hfrat, ← pow_mul, mul_comm (n - d) d] at hker
  have hK : Nat.card (frattiniQuotientMulAut N).ker ≤ 2 ^ (d * (n - d)) :=
    Nat.le_of_dvd (by positivity) hker
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hPcard : Nat.card P ≤ 3 ^ (d / 2 + (d / 2).factorial.factorization 3) :=
    Nat.le_of_dvd (by positivity) (card_sylow_three_frattini_image_dvd_three_pow_frattini hP P)
  have hC (σ : MulAut N) (_ : orderOf σ = 3) :
      Nat.card (Subgroup.centralizer ({σ} : Set (MulAut N))) ≤
        Nat.card (frattiniQuotientMulAut N).range * 2 ^ (d * (n - d)) := by
    have h := card_centralizer_le_card_range_mul_card_subgroupOf_ker
      (frattiniQuotientMulAut N) σ
    have hCd : Nat.card ((Subgroup.centralizer ({σ} : Set (MulAut N))).subgroupOf
        (frattiniQuotientMulAut N).ker) ≤ Nat.card (frattiniQuotientMulAut N).ker :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    exact h.trans (Nat.mul_le_mul_left _ (hCd.trans hK))
  have hB : (Nat.card P - 1) / 2 ≤
      (3 ^ (d / 2 + (d / 2).factorial.factorization 3) - 1) / 2 := by omega
  exact (gWith_nontrivial_dihedral_rotation_le N hN P hC).trans
    (Nat.mul_le_mul_right _ hB)

end Erdos1160

/-- info: 'Erdos1160.gWith_nontrivial_dihedral_rotation_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nontrivial_dihedral_rotation_rank_le

module

public import Erdos1160.BinaryOddSylowAut
public import Erdos1160.NormalizerSylowTwo
public import Erdos1160.PrimeDihedralChart
public import Erdos1160.PrimeDihedralLifts

/-!
# Binary-kernel extensions with a dihedral quotient of order twice an odd prime
-/

@[expose] public section

open MulAction

namespace Erdos1160

private theorem exists_prime_dihedral_lifts_in_sylow
    {N E : Type} [Group N] [Finite N] [Group E] [Finite E] {p r : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hN : Nat.card N = 2 ^ r)
    (S : GroupExtension N E (DihedralGroup p)) (R : Sylow p (MulAut N)) :
    ∃ T : GroupExtension N E (DihedralGroup p), ∃ d : T.DihedralPrimeLifts,
      T.conjAct d.rotation ∈ R.toSubgroup := by
  have hE : Nat.card E = p * 2 ^ (r + 1) := by
    rw [Nat.card_congr S.normalizedSection.coordinateEquiv.symm, Nat.card_prod, hN,
      DihedralGroup.nat_card, pow_succ]
    ac_rfl
  obtain ⟨z, t, hz, ht, hzp, hinv⟩ := prime_dihedral_lifts hp2 S.rightHom
    S.rightHom_surjective hE
  let f := S.conjAct z
  have hf : f ^ p = 1 := by
    change S.conjAct z ^ p = 1
    rw [← map_pow, hzp, map_one]
  have hP : IsPGroup p (Subgroup.zpowers f) :=
    IsPGroup.of_card_dvd_pow (n := 1) (by
      rw [Nat.card_zpowers, pow_one]
      exact orderOf_dvd_of_pow_eq_one hf)
  obtain ⟨P, hP⟩ := hP.exists_le_sylow
  obtain ⟨e, he⟩ := exists_smul_eq (MulAut N) P R
  let T := changeKernel e⁻¹ S
  let d : T.DihedralPrimeLifts := ⟨z, t, hz, ht, hzp, hinv⟩
  refine ⟨T, d, ?_⟩
  change (changeKernel e⁻¹ S).conjAct z ∈ R.toSubgroup
  rw [conjAct_changeKernel_eq, inv_inv]
  change MulAut.conj e f ∈ (R : Set (MulAut N))
  rw [← he, Sylow.coe_smul]
  exact Set.smul_mem_smul_set (hP (Subgroup.mem_zpowers f))

/-- Rotation actions lie in a chosen Sylow subgroup, whose cardinality
bounds their contribution to the extension code. -/
theorem gWith_dihedralPrime_fixed_kernel_le_of_sylow_card
    (N : Type) [Group N] [Finite N] {p r b : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hN : Nat.card N = 2 ^ r)
    (R : Sylow p (MulAut N)) (hR : Nat.card R ≤ b) :
    gWith (fun E => Nonempty (GroupExtension N E (DihedralGroup p)))
      (Nat.card N * (2 * p)) ≤ b * (2 ^ r) ^ r * 2 ^ r := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let P (E : FiniteGrp.{0}) := Nonempty (GroupExtension N E (DihedralGroup p))
  let X := classesWith P (Nat.card N * (2 * p))
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension N E (DihedralGroup p))
      (d : S.DihedralPrimeLifts), S.conjAct d.rotation ∈ R.toSubgroup ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, ⟨S⟩⟩, hE⟩ := x.property
    obtain ⟨T, d, hd⟩ := exists_prime_dihedral_lifts_in_sylow hp2 hN S R
    exact ⟨E, T, d, hd, hE⟩
  choose E S d hd using hrep
  let encode (x : X) : (R × MulAut N) × N :=
    ((⟨(S x).conjAct (d x).rotation, (hd x).1⟩, (S x).conjAct (d x).reflection), (d x).square)
  have hinj : Function.Injective encode := by
    intro x y hxy
    have h := (d x).mulEquiv_of_same_data (d y)
      (congrArg (fun v : (R × MulAut N) × N => v.1.1.val) hxy)
      (congrArg (fun v : (R × MulAut N) × N => v.1.2) hxy)
      (congrArg Prod.snd hxy)
    apply Subtype.ext
    exact (hd x).2.symm.trans (((cls_eq_iff _ _).2 h).trans (hd y).2)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ((R × MulAut N) × N) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card R * Nat.card (MulAut N) * Nat.card N := by
      rw [Nat.card_prod, Nat.card_prod]
    _ ≤ b * (2 ^ r) ^ r * 2 ^ r := by
      rw [hN]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hR (card_mulAut_le_of_card_two_pow N hN))

/-- A fixed binary kernel gives one normalized rotation action, one reflection
action, and one square value as a code for each extension class. -/
theorem gWith_dihedralPrime_fixed_kernel_le
    (N : Type) [Group N] [Finite N] {p r : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hN : Nat.card N = 2 ^ r) :
    gWith (fun E => Nonempty (GroupExtension N E (DihedralGroup p)))
      (Nat.card N * (2 * p)) ≤ 2 ^ (r * r + 3 * r) := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let R : Sylow p (MulAut N) := default
  refine (gWith_dihedralPrime_fixed_kernel_le_of_sylow_card N hp2 hN R
    (card_sylow_odd_prime_mulAut_le_four_pow hp2 hN R)).trans_eq ?_
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

/-- Sum the fixed-kernel bound over the binary kernels of order two to the
power r. -/
theorem gWith_extensionOfKernelOrder_dihedralPrime_le {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) :
    gWith (ExtensionOfKernelOrder (2 ^ r) (DihedralGroup p)) (2 ^ r * (2 * p)) ≤
      g (2 ^ r) * 2 ^ (r * r + 3 * r) := by
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E (DihedralGroup p)))
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    have h := gWith_dihedralPrime_fixed_kernel_le N hp2 hN
    rwa [hN] at h

end Erdos1160

/-- info: 'Erdos1160.gWith_extensionOfKernelOrder_dihedralPrime_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extensionOfKernelOrder_dihedralPrime_le

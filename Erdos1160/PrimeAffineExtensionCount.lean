module

public import Erdos1160.BinaryOddSylowAut
public import Erdos1160.NormalizerSylowTwo
public import Erdos1160.PrimeAffineChart
public import Erdos1160.PrimeAffineLifts

/-!
# Binary-kernel extensions with cyclic semidirect quotients
-/

@[expose] public section

open MulAction

namespace Erdos1160

variable {p u : ℕ}
variable (φ : Multiplicative (ZMod (2 ^ u)) →* MulAut (Multiplicative (ZMod p)))

local notation "Q" => Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (2 ^ u))

private theorem exists_prime_affine_lifts_in_sylow
    {N E : Type} [Group N] [Finite N] [Group E] [Finite E] {r : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hN : Nat.card N = 2 ^ r)
    (S : GroupExtension N E Q) (R : Sylow p (MulAut N)) :
    ∃ T : GroupExtension N E Q, ∃ d : T.PrimeAffineLifts,
      T.conjAct d.rotation ∈ R.toSubgroup := by
  have hQ : Nat.card Q = p * 2 ^ u := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
    simp
  have hE : Nat.card E = p * 2 ^ (r + u) := by
    rw [Nat.card_congr S.normalizedSection.coordinateEquiv.symm, Nat.card_prod, hN,
      hQ, pow_add]
    ac_rfl
  obtain ⟨z, t, hz, ht, hzp, hconj⟩ := prime_affine_lifts hp2 φ S.rightHom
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
  let d : T.PrimeAffineLifts := ⟨z, t, hz, ht, hzp, hconj⟩
  refine ⟨T, d, ?_⟩
  change (changeKernel e⁻¹ S).conjAct z ∈ R.toSubgroup
  rw [conjAct_changeKernel_eq, inv_inv]
  change MulAut.conj e f ∈ (R : Set (MulAut N))
  rw [← he, Sylow.coe_smul]
  exact Set.smul_mem_smul_set (hP (Subgroup.mem_zpowers f))

/-- A fixed binary kernel gives one normalized rotation action, one complement
action, and one full power value as a code for each extension class. -/
theorem gWith_primeAffine_fixed_kernel_le
    (N : Type) [Group N] [Finite N] {r : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hN : Nat.card N = 2 ^ r) :
    gWith (fun E => Nonempty (GroupExtension N E Q))
      (Nat.card N * (p * 2 ^ u)) ≤ 2 ^ (r * r + 3 * r) := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let R : Sylow p (MulAut N) := default
  let P (E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  let X := classesWith P (Nat.card N * (p * 2 ^ u))
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension N E Q)
      (d : S.PrimeAffineLifts), S.conjAct d.rotation ∈ R.toSubgroup ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, ⟨S⟩⟩, hE⟩ := x.property
    obtain ⟨T, d, hd⟩ := exists_prime_affine_lifts_in_sylow φ hp2 hN S R
    exact ⟨E, T, d, hd, hE⟩
  choose E S d hd using hrep
  let encode (x : X) : (R × MulAut N) × N :=
    ((⟨(S x).conjAct (d x).rotation, (hd x).1⟩, (S x).conjAct (d x).complement), (d x).complementPower)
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
    _ ≤ (4 ^ r * (2 ^ r) ^ r) * 2 ^ r := by
      rw [hN]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (card_sylow_odd_prime_mulAut_le_four_pow hp2 hN R)
        (card_mulAut_le_of_card_two_pow N hN))
    _ = _ := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

/-- Sum the fixed-kernel bound over the binary kernels of order two to the
power r. -/
theorem gWith_extensionOfKernelOrder_primeAffine_le
    [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) :
    gWith (ExtensionOfKernelOrder (2 ^ r) Q) (2 ^ r * (p * 2 ^ u)) ≤
      g (2 ^ r) * 2 ^ (r * r + 3 * r) := by
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q))
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    have h := gWith_primeAffine_fixed_kernel_le φ N hp2 hN
    rwa [hN] at h

end Erdos1160

/-- info: 'Erdos1160.gWith_extensionOfKernelOrder_primeAffine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extensionOfKernelOrder_primeAffine_le

module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.OrderOfElement

/-!
# The coprime commutator complement

A normal abelian kernel splits into fixed elements and commutators under
an action by a group of coprime order. The norm over the acting group
controls both parts.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators IsMulCommutative Pointwise commutatorElement

namespace Erdos1160

private noncomputable def automorphismNorm {R K : Type*} [Group R] [Fintype R] [CommGroup K]
    (φ : R →* MulAut K) : K →* K where
  toFun x := ∏ r : R, φ r x
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, Finset.prod_mul_distrib]

private theorem automorphismNorm_fixed {R K : Type*} [Group R] [Fintype R] [CommGroup K]
    (φ : R →* MulAut K) (x : K) (r : R) : φ r (automorphismNorm φ x) = automorphismNorm φ x := by
  change φ r (∏ s : R, φ s x) = ∏ s : R, φ s x
  rw [map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft r) _ _ fun s => by
    rw [Equiv.coe_mulLeft, map_mul]
    rfl

private theorem automorphismNorm_invariant {R K : Type*} [Group R] [Fintype R] [CommGroup K]
    (φ : R →* MulAut K) (x : K) (r : R) : automorphismNorm φ (φ r x) = automorphismNorm φ x := by
  change (∏ s : R, φ s (φ r x)) = ∏ s : R, φ s x
  exact Fintype.prod_equiv (Equiv.mulRight r) _ _ fun s => by
    rw [Equiv.coe_mulRight, map_mul]
    rfl

/-- If `H = K R` is normal in `G`, with `K` normal abelian and of order
coprime to `R`, the Frattini factorization gives a complement to `[H, K]`. -/
theorem coprime_commutator_complement_normalizer {G : Type*} [Group G] [Finite G]
    (K H R : Subgroup G) [K.Normal] [H.Normal] [IsMulCommutative K]
    (hKR : K ⊔ R = H) (hcop : Nat.Coprime (Nat.card K) (Nat.card R))
    (hFrattini : Subgroup.normalizer (R : Set G) ⊔ H = ⊤) :
    ⁅H, K⁆.IsComplement' (Subgroup.normalizer (R : Set G)) := by
  classical
  let : Fintype R := Fintype.ofFinite R
  let D := ⁅H, K⁆
  let N := Subgroup.normalizer (R : Set G)
  let φ : R →* MulAut K := (MulAut.conjNormal (H := K)).comp R.subtype
  let n := automorphismNorm φ
  have hD : D = ⁅R, K⁆ := by
    change ⁅H, K⁆ = _
    rw [← hKR, Subgroup.commutator_sup_right,
      Subgroup.commutator_self_eq_bot_iff.mpr inferInstance, bot_sup_eq]
  have hDker : D ≤ n.ker.map K.subtype := by
    rw [hD]
    apply Subgroup.commutator_le.mpr
    intro r hr x hx
    let r' : R := ⟨r, hr⟩
    let x' : K := ⟨x, hx⟩
    refine ⟨φ r' x' * x'⁻¹, ?_, rfl⟩
    change n (φ r' x' * x'⁻¹) = 1
    rw [map_mul, map_inv, automorphismNorm_invariant φ x' r', mul_inv_cancel]
  have hKdisj : Disjoint K R := Subgroup.disjoint_of_coprime_natCard hcop
  have hKNfixed (x : K) (hx : (x : G) ∈ N) (r : R) : φ r x = x := by
    have hKmem : ⁅(x : G), (r : G)⁆ ∈ K :=
      Subgroup.commutator_le_left K R (Subgroup.commutator_mem_commutator x.property r.property)
    have hRmem : ⁅(x : G), (r : G)⁆ ∈ R :=
      R.mul_mem ((Subgroup.mem_normalizer_iff.mp hx r).mp r.property) (R.inv_mem r.property)
    have hOne := Subgroup.disjoint_def.mp hKdisj hKmem hRmem
    apply Subtype.ext
    change (r : G) * (x : G) * (r : G)⁻¹ = x
    exact mul_inv_eq_iff_eq_mul.mpr (commutatorElement_eq_one_iff_mul_comm.mp hOne).symm
  have hDdisj : Disjoint D N := by
    apply Subgroup.disjoint_def.mpr
    intro x hx hxN
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp (hDker hx)
    have hEq : n y = y ^ Nat.card R := by
      change (∏ r : R, φ r y) = _
      simp [hKNfixed y hxN, Nat.card_eq_fintype_card]
    have hpow : y ^ Nat.card R = 1 := hEq.symm.trans (MonoidHom.mem_ker.mp hy)
    have hy1 : y = 1 := (powCoprime hcop).injective (hpow.trans (powCoprime_one hcop).symm)
    exact congrArg (fun z : K => (z : G)) hy1
  have hKN : K ≤ D ⊔ N := by
    intro a ha
    obtain ⟨x, hx⟩ := (powCoprime hcop).surjective (⟨a, ha⟩ : K)
    have hxPow : x ^ Fintype.card R = (⟨a, ha⟩ : K) := by
      change x ^ Nat.card R = (⟨a, ha⟩ : K) at hx
      simpa only [Nat.card_eq_fintype_card] using hx
    have hDiff : n x * (⟨a, ha⟩ : K)⁻¹ ∈ D.subgroupOf K := by
      have hp : (∏ r : R, φ r x * x⁻¹) ∈ D.subgroupOf K := by
        apply Subgroup.prod_mem
        intro r _
        change ⁅(r : G), (x : G)⁆ ∈ D
        rw [hD]
        exact Subgroup.commutator_mem_commutator r.property x.property
      change (∏ r : R, φ r x) * (⟨a, ha⟩ : K)⁻¹ ∈ D.subgroupOf K
      simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow, hxPow] using hp
    have hNX : (n x : G) ∈ N := by
      apply Subgroup.centralizer_le_normalizer _
      apply Subgroup.mem_centralizer_iff.mpr
      intro r hr
      have hf := congrArg (fun y : K => (y : G)) (automorphismNorm_fixed φ x (⟨r, hr⟩ : R))
      change r * (n x : G) * r⁻¹ = n x at hf
      exact (mul_inv_eq_iff_eq_mul.mp hf)
    have hDX : (n x : G) * a⁻¹ ∈ D := hDiff
    simpa [mul_inv_rev, mul_assoc] using Subgroup.mul_mem_sup (D.inv_mem hDX) hNX
  have hTop : D ⊔ N = ⊤ := by
    apply top_unique
    rw [← hFrattini, ← hKR]
    exact sup_le le_sup_right (sup_le hKN (Subgroup.le_normalizer.trans le_sup_right))
  exact Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hDdisj (by
    rw [← Subgroup.normal_mul, hTop, Subgroup.coe_top])

end Erdos1160

/-- info: 'Erdos1160.coprime_commutator_complement_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.coprime_commutator_complement_normalizer

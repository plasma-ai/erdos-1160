module

public import Erdos1160.Order1536RankSixFixedFourElementary
import Erdos1160.FrattiniQuotientStructure
import Mathlib.GroupTheory.FixedPointFree

/-!
# Reflections above a rotation fixing the rank-six Frattini subgroup

A kernel automorphism gives a homomorphism from the group to its central
elementary abelian Frattini subgroup. Commuting with the rotation makes
this homomorphism invariant under a fixed-point-free quotient action.
-/

@[expose] public section

namespace Erdos1160

/-- With four fixed elements all in the rank-six Frattini subgroup, the
rotation has trivial centralizer in the kernel of the Frattini action. -/
theorem card_order256_rank_six_frattini_kernel_centralizer_le_one_of_four_fixed
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 6)
    (a : MulAut N) (ha : orderOf a = 3) (hfix : Nat.card {x : N // a x = x} = 4)
    (hpoint : ∀ x : frattini N, a (x : N) = x) :
    Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf
      (frattiniQuotientMulAut N).ker) ≤ 1 := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := frattini N
  let K := (Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf
    (frattiniQuotientMulAut N).ker
  let q := QuotientGroup.mk' F
  let u := frattiniQuotientMulAut N a
  let Fix := a.toMonoidHom.eqLocus (MonoidHom.id N)
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hF : Nat.card F = 4 := by
    have hc := F.card_eq_card_quotient_mul_card_subgroup
    rw [hN, card_frattini_quotient_two_pow_rank hp, hr] at hc
    omega
  have hEq : F = Fix := Subgroup.eq_of_le_of_card_ge
    (fun x hx => hpoint ⟨x, hx⟩) (hF.trans hfix.symm).ge
  have hfree (x : N ⧸ F) (hx : u x = x) : x = 1 := by
    obtain ⟨y, hy, hf⟩ := exists_frattini_fixed_lift hp a ha x hx
    have hyF : y ∈ F := hEq.symm ▸ (show y ∈ Fix from hf)
    exact hy.symm.trans ((QuotientGroup.eq_one_iff y).mpr hyF)
  have hsurj : Function.Surjective (MonoidHom.commutatorMap u) :=
    MonoidHom.FixedPointFree.commutatorMap_surjective (φ := u) hfree
  have hcent := order256_rank_six_frattini_central_of_four_fixed hN hr a ha hfix
  have hAb := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hF
  have htriv (b : K) : b = 1 := by
    let e : MulAut N := b.val
    have hcomm : Commute e a :=
      Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_subgroupOf.mp b.property)
    let d (x : N) : F := ⟨e x / x, QuotientGroup.eq_iff_div_mem.mp
      (DFunLike.congr_fun (MonoidHom.mem_ker.mp b.val.property) (QuotientGroup.mk x))⟩
    let δ : N →* F :=
      { toFun := d
        map_one' := Subtype.ext (by change e 1 / 1 = 1; simp)
        map_mul' := fun x y => Subtype.ext (by
          change e (x * y) / (x * y) = (e x / x) * (e y / y)
          have hc : Commute (e y / y) x :=
            (Subgroup.mem_center_iff.mp (hcent (d y).property) x).symm
          calc
            _ = e x * (e y / y) * x⁻¹ := by
              simp only [map_mul, div_eq_mul_inv, mul_inv_rev, mul_assoc]
            _ = e x * x⁻¹ * (e y / y) := by
              rw [mul_assoc, hc.inv_right.eq, ← mul_assoc]
            _ = _ := by rw [div_eq_mul_inv (e x)]) }
    have hδ (x : N) : δ (a x) = δ x := by
      apply Subtype.ext
      change e (a x) / a x = e x / x
      have he : e (a x) = a (e x) := DFunLike.congr_fun hcomm.eq x
      rw [he, ← map_div]
      exact hpoint (δ x)
    have hker : F ≤ δ.ker := by
      change frattini N ≤ δ.ker
      rw [← exponentTwoLayer_top_eq_frattini hp]
      exact exponentTwoLayer_top_le_ker δ (fun x y => hAb.is_comm.comm (δ x) (δ y))
        (fun x => order256_rank_six_frattini_sq_eq_one_of_four_fixed hN hr a ha hfix (δ x))
    let ψ := QuotientGroup.lift F δ hker
    have hinv (y : N ⧸ F) : ψ (u y) = ψ y := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective F y
      exact hδ x
    apply Subtype.ext
    apply Subtype.ext
    apply MulEquiv.ext
    change ∀ x, e x = x
    intro x
    obtain ⟨w, hw⟩ := hsurj (q x)
    change w / u w = q x at hw
    have hd : δ x = 1 := by
      change ψ (q x) = 1
      rw [← hw, map_div, hinv, div_self']
    exact div_eq_one.mp (congrArg Subtype.val hd)
  exact Finite.card_le_one_iff_subsingleton.mpr ⟨fun x y => (htriv x).trans (htriv y).symm⟩

end Erdos1160

/--
info: 'Erdos1160.card_order256_rank_six_frattini_kernel_centralizer_le_one_of_four_fixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order256_rank_six_frattini_kernel_centralizer_le_one_of_four_fixed

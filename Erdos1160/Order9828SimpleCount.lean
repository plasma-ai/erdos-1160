module

public import Erdos1160.Order9828Overgroups
public import Erdos1160.Order9828SharedDegree
import Erdos1160.PrimeOrderPermutationInventory

public section

open Subgroup Equiv Finset
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192 in
theorem gWith_order9828_simple_le :
    gWith (fun G => IsSimpleGroup G) 9828 ≤ 10640780605471889341497600 := by
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let A := Perm (Fin 28)
  have hex (i : Fin 2) : ∃ v : A, v.cycleType = Multiset.replicate (i.val + 1) 13 := by
    apply (Perm.exists_with_cycleType_iff (Fin 28)).mpr
    refine ⟨?_, fun a ha => ?_⟩
    · rw [Multiset.sum_replicate,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      have := i.isLt
      omega
    · rw [(Multiset.mem_replicate.mp ha).2]; decide
  let v (i : Fin 2) := (hex i).choose
  let I := {a : A // orderOf a = 7}
  let code (c : Fin 2 × I) := cls (FiniteGrp.of ↥(zpowers (v c.1) ⊔ zpowers c.2.val))
  have hcov : classesWith (fun G => IsSimpleGroup G) 9828 ⊆ Set.range code := by
    rintro _ ⟨G,⟨hG,hi⟩,rfl⟩
    let : IsSimpleGroup G := hi
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 9828))
      rw [hG] at h
      omega
    obtain ⟨f,hf⟩ := exists_faithful_action_of_simple_order9828 G hG hns
    obtain ⟨z,t,hz,ht,hgen⟩ := order9828_generators G hG hns
    have ho := (orderOf_injective f hf z).trans hz
    have htype := Perm.cycleType_of_pow_prime_eq_one (ho ▸ pow_orderOf_eq_one (f z))
    have hsum := (f z).sum_cycleType_le
    rw [htype,Multiset.sum_replicate,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    have hpos : (f z).cycleType.card ≠ 0 := by
      intro h
      rw [Perm.card_cycleType_eq_zero.mp h,orderOf_one] at ho
      contradiction
    let i : Fin 2 := ⟨(f z).cycleType.card - 1,by omega⟩
    have hv : (f z).cycleType = (v i).cycleType := by
      rw [(hex i).choose_spec]
      exact htype.trans (congrArg (Multiset.replicate · 13) (by dsimp [i]; omega))
    obtain ⟨b,hb⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq hv)
    let F := (MulAut.conj b).toMonoidHom.comp f
    have hj : Function.Injective F := (MulAut.conj b).injective.comp hf
    have hF : F z = v i := hb
    have h2 : orderOf (F t) = 7 := (orderOf_injective F hj t).trans ht
    have himg : F.range = zpowers (v i) ⊔ zpowers (F t) := by
      rw [← Subgroup.map_top,← hgen,Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers,hF]
    refine ⟨(i,⟨F t,h2⟩),((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr himg)⟩).symm⟩
  have hh := (Set.ncard_le_ncard hcov (Set.finite_range _)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)
  apply hh.trans
  rw [Nat.card_prod,Nat.card_fin]
  have h7 := card_prime_order_permutations_le_type_sum (d := 28) Nat.prime_seven
  simp_rw [Perm.card_of_cycleType,Fintype.card_fin] at h7
  exact (Nat.mul_le_mul_left 2 h7).trans (by decide +kernel)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order9828_simple_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order9828_simple_le

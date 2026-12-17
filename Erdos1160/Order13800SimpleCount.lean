module

public import Erdos1160.Order13800Generators
import Erdos1160.Order5616Involutions

public section

open Subgroup Equiv Finset
namespace Erdos1160.SeedFourteen

theorem gWith_order13800_simple_le :
    gWith (fun G => IsSimpleGroup G) 13800 ≤ 18174407807933446339650288852992 := by
  classical
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let A := Perm (Fin 46)
  have hex (i : Fin 2) : ∃ v : A, v.cycleType = Multiset.replicate (i.val + 1) 23 := by
    apply (Perm.exists_with_cycleType_iff (Fin 46)).mpr
    refine ⟨?_, fun a ha => ?_⟩
    · rw [Multiset.sum_replicate,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      have := i.isLt
      omega
    · rw [(Multiset.mem_replicate.mp ha).2]; decide
  let v (i : Fin 2) := (hex i).choose
  let I := Order5616.Involution 46
  let code (c : Fin 2 × I) := cls (FiniteGrp.of ↥(zpowers (v c.1) ⊔ zpowers c.2.val))
  have hcov : classesWith (fun G => IsSimpleGroup G) 13800 ⊆ Set.range code := by
    rintro _ ⟨G,⟨hG,hi⟩,rfl⟩
    let : IsSimpleGroup G := hi
    obtain ⟨f,hf⟩ := SeedThirteen.exists_faithful_action_of_simple_order13800 G hG
    obtain ⟨z,t,hz,ht,hgen⟩ := SeedThirteen.order13800_generators G hG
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
      exact htype.trans (congrArg (Multiset.replicate · 23) (by dsimp [i]; omega))
    obtain ⟨b,hb⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq hv)
    let F := (MulAut.conj b).toMonoidHom.comp f
    have hj : Function.Injective F := (MulAut.conj b).injective.comp hf
    have hF : F z = v i := hb
    have h2 : (F t)^2 = 1 := by rw [← map_pow,show t^2 = 1 from ht ▸ pow_orderOf_eq_one t,map_one]
    have himg : F.range = zpowers (v i) ⊔ zpowers (F t) := by
      rw [← Subgroup.map_top,← hgen,Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers,hF]
    refine ⟨(i,⟨F t,h2⟩),((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr himg)⟩).symm⟩
  have hh := (Set.ncard_le_ncard hcov (Set.finite_range _)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)
  apply hh.trans
  rw [Nat.card_prod,Nat.card_fin]
  exact (Nat.mul_le_mul_left 2 (Order5616.card_involution_le 46)).trans (by decide +kernel)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order13800_simple_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order13800_simple_le

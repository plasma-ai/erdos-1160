module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.ZMod.UnitsCyclic

@[expose] public section

open MulAction

namespace Erdos1160

private theorem exists_nontrivial_normal_abelian {G : Type*} [Group G] [Nontrivial G]
    [Group.IsSolvable G] : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N := by
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := G)
  induction n with
  | zero => exact (top_ne_bot hn).elim
  | succ n ih =>
    by_cases hN : derivedSeries G n = ⊥
    · exact ih hN
    · exact ⟨derivedSeries G n, derivedSeries_normal G n, hN, Subgroup.commutator_self_eq_bot_iff.mp hn⟩

private theorem isPreprimitive_of_card_prime {G X : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [IsPretransitive G X] (x : X) {p : ℕ} (hp : p.Prime) (hcard : Nat.card X = p) :
    IsPreprimitive G X := by
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hp.one_lt)
  have hi : (stabilizer G x).index = p := (index_stabilizer_of_transitive G x).trans hcard
  apply (isCoatom_stabilizer_iff_preprimitive G x).mp
  refine ⟨fun h => hp.ne_one (hi.symm.trans (Subgroup.index_eq_one.mpr h)), ?_⟩
  intro K hK
  have hd := Subgroup.index_dvd_of_le hK.le
  rw [hi] at hd
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact Subgroup.index_eq_one.mp h
  · exact (hK.ne (Subgroup.eq_of_index_dvd_index hK.le (by rw [hi,h]))).elim

/-- A solvable faithful transitive action of prime degree has a normal regular cyclic
subgroup. Its point stabilizer embeds into the automorphisms of that subgroup. -/
theorem solvable_prime_degree_affine_split {G X : Type*} [Group G] [Finite G]
    [Finite X] [MulAction G X] [FaithfulSMul G X] [IsPretransitive G X] [Group.IsSolvable G]
    (x : X) {p : ℕ} (hp : p.Prime) (hcard : Nat.card X = p) :
    ∃ (N : Subgroup G) (hN : N.Normal), letI := hN
      Nat.card N = p ∧ IsCyclic N ∧ IsCyclic (stabilizer G x) ∧
        N.IsComplement' (stabilizer G x) ∧
        Nonempty (SemidirectProduct N (stabilizer G x)
          (N.normalizerMonoidHom.comp (Subgroup.inclusion (N.normalizer_eq_top ▸ le_top))) ≃* G) ∧
        Nat.card G ∣ p * (p - 1) := by
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hp.one_lt)
  let : Nontrivial G := by
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨g,hg⟩ := exists_smul_eq G x y
    exact ⟨⟨g,1,fun h => hy (by simpa [h] using hg.symm)⟩⟩
  let : IsPreprimitive G X := isPreprimitive_of_card_prime x hp hcard
  obtain ⟨N,hN,hn,hcomm⟩ := exists_nontrivial_normal_abelian (G := G)
  let := hN
  let := hcomm
  have hfixed : fixedPoints N X ≠ Set.univ := by
    intro h
    apply hn
    apply bot_unique
    intro n hnN
    let a : N := ⟨n,hnN⟩
    have ha : a = 1 := by
      apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
      intro y
      have hy : y ∈ fixedPoints N X := by rw [h]; exact Set.mem_univ _
      rw [one_smul]
      exact (mem_fixedPoints.mp hy) a
    exact congrArg Subtype.val ha
  let : IsPretransitive N X := IsQuasiPreprimitive.isPretransitive_of_normal hfixed
  let ev (a : N) : X := a • x
  have hEv : Function.Injective ev := by
    intro a b h
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨g,rfl⟩ := exists_smul_eq N x y
    change a • x = b • x at h
    rw [← mul_smul,← mul_smul,mul_comm' a g,mul_comm' b g,mul_smul,mul_smul,h]
  have hsurj : Function.Surjective ev := fun y => exists_smul_eq N x y
  let e := Equiv.ofBijective ev ⟨hEv,hsurj⟩
  have horder : Nat.card N = p := (Nat.card_congr e).trans hcard
  have hComplement : N.IsComplement' (stabilizer G x) := by
    apply Subgroup.isComplement'_stabilizer x
    · intro n hnFix
      exact hEv (show ev n = ev 1 by simpa [ev] using hnFix)
    · intro g
      exact exists_smul_eq N (g • x) x
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic N := isCyclic_of_prime_card horder
  let c : stabilizer G x →* MulAut N := (MulAut.conjNormal (H := N)).comp (stabilizer G x).subtype
  have hc : Function.Injective c := by
    rw [injective_iff_map_eq_one]
    intro g hg
    apply Subtype.ext
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨n,hnHere⟩ := hsurj y
    change (n : G) • x = y at hnHere
    have hfix : (g : G) • x = x := g.property
    have hconj : (g : G) * (n : G) * (g : G)⁻¹ = n :=
      congrArg Subtype.val (DFunLike.congr_fun hg n)
    have hcentral : (g : G) * (n : G) = (n : G) * (g : G) := by
      simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (fun z : G => z * (g : G)) hconj
    change (g : G) • y = (1 : G) • y
    rw [← hnHere,← mul_smul,hcentral,mul_smul,hfix,one_smul]
  have hdiv := Subgroup.card_dvd_of_injective c hc
  rw [IsCyclic.card_mulAut, horder, Nat.totient_prime hp] at hdiv
  have hprod := (stabilizer G x).index_mul_card
  rw [index_stabilizer_of_transitive G x, hcard] at hprod
  let : IsCyclic (ZMod (Nat.card N))ˣ := by rw [horder]; infer_instance
  let a := IsCyclic.mulAutMulEquiv N
  let : IsCyclic (MulAut N) := isCyclic_of_injective a.toMonoidHom a.injective
  exact ⟨N,hN,horder,inferInstance,isCyclic_of_injective c hc,hComplement,
    ⟨SemidirectProduct.mulEquivSubgroup hComplement⟩,hprod ▸ Nat.mul_dvd_mul_left p hdiv⟩

/-- For a solvable faithful transitive action of prime degree, the actual normal cyclic
subgroup complements a point stabilizer and the group order divides `p * (p - 1)`. -/
theorem normal_cyclic_complement_and_order_of_solvable_prime_degree {G X : Type*} [Group G] [Finite G]
    [Finite X] [MulAction G X] [FaithfulSMul G X] [IsPretransitive G X] [Group.IsSolvable G]
    (x : X) {p : ℕ} (hp : p.Prime) (hcard : Nat.card X = p) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ∧ N.IsComplement' (stabilizer G x) ∧
      Nat.card G ∣ p * (p - 1) := by
  obtain ⟨N,hN,horder,_,_,hcomp,_,hdiv⟩ := solvable_prime_degree_affine_split (G := G) x hp hcard
  exact ⟨N,hN,horder,hcomp,hdiv⟩

/-- info: 'Erdos1160.solvable_prime_degree_affine_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms solvable_prime_degree_affine_split

/-- info: 'Erdos1160.normal_cyclic_complement_and_order_of_solvable_prime_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_cyclic_complement_and_order_of_solvable_prime_degree

end Erdos1160

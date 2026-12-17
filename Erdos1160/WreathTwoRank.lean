module

public import Erdos1160.GroupExtensionRank
public import Erdos1160.WreathTwo
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.IndexNormal

/-!
# Generator rank in a wreath product by a group of order two

An index-two normal subgroup of the base group gives a quotient of the
wreath product of order at most eight. When the quotient has order eight,
it has a cyclic subgroup of index two.
-/

@[expose] public section

namespace Erdos1160

local instance wreathTwoRankPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance wreathTwoRankFinite (G : Type*) [Group G] [Finite G] :
    Finite (WreathTwo G) :=
  Finite.of_equiv ((G × G) × WreathTwoC2) SemidirectProduct.equivProd.symm

private def wreathTwoMap {G Q : Type*} [Group G] [Group Q] (f : G →* Q) :
    WreathTwo G →* WreathTwo Q :=
  SemidirectProduct.map (f.prodMap f) (MonoidHom.id _) fun t => by
    apply MonoidHom.ext
    intro x
    rcases wreathTwo_c2_cases t with rfl | rfl
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        map_one, MulAut.one_apply]
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
        wreathSwapAction_swap, MonoidHom.coe_prodMap]; rfl

private theorem rank_subgroup_wreathTwo_le_two_of_card_le_two
    {Q : Type*} [Group Q] [Finite Q] (hQ : Nat.card Q ≤ 2) (K : Subgroup (WreathTwo Q)) :
    Group.rank K ≤ 2 := by
  have hpos : 0 < Nat.card Q := Nat.card_pos
  have hcases : Nat.card Q = 1 ∨ Nat.card Q = 2 := by omega
  rcases hcases with hcard | hcard
  · have hc : Nat.card (WreathTwo Q) = 2 := by rw [card_wreathTwo, hcard]; decide
    let : IsCyclic (WreathTwo Q) := isCyclic_of_prime_card hc
    let : IsCyclic K := isCyclic_of_injective K.subtype K.subtype_injective
    exact rank_le_one_of_isCyclic.trans (by decide)
  · let : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
    obtain ⟨x, hx⟩ := exists_ne (1 : Q)
    have hx2 : x ^ 2 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hcard ▸ orderOf_dvd_natCard x)
    let y : WreathTwo Q := ⟨(x, 1), wreathTwoSwap⟩
    have hy2 : y ^ 2 = ⟨(x, x), 1⟩ := by
      simp only [y, wreathTwo_swap_sq, mul_one, one_mul]
    have hne : y ^ 2 ≠ 1 := fun h =>
      hx (congrArg (fun z : WreathTwo Q => z.left.1) (hy2.symm.trans h))
    have hy4 : y ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hy2, wreathTwo_one_sq, hx2]; rfl
    have ho : orderOf y = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) hne hy4
    let C := Subgroup.zpowers y
    have hC : Nat.card C = 4 := (Nat.card_zpowers y).trans ho
    have hi : C.index = 2 := by
      have h := C.card_mul_index
      rw [hC, card_wreathTwo, hcard] at h
      omega
    let : C.Normal := Subgroup.normal_of_index_eq_two hi
    exact rank_subgroup_le_two_of_cyclic_index_dvd_two C (by rw [hi]) K

private theorem rank_le_twice_of_injective_prod
    {G D : Type*} [Group G] [Finite G] [Group D] [Finite D] {d : ℕ}
    (hd : ∀ K : Subgroup D, Group.rank K ≤ d)
    (f : G →* D × D) (hf : Function.Injective f) :
    Group.rank G ≤ 2 * d := by
  let p := (MonoidHom.fst D D).comp f
  let q := (MonoidHom.snd D D).comp (f.comp p.ker.subtype)
  have hq : Function.Injective q := by
    intro x y h
    apply Subtype.ext
    apply hf
    exact Prod.ext ((MonoidHom.mem_ker.mp x.property).trans
      (MonoidHom.mem_ker.mp y.property).symm) h
  have hp : Group.rank p.range ≤ d := hd p.range
  have hk : Group.rank p.ker ≤ d :=
    (Group.rank_congr (MonoidHom.ofInjective hq)).trans_le (hd q.range)
  exact (rank_le_rank_ker_add_rank_range p).trans (by simpa only [two_mul] using add_le_add hk hp)

private def wreathTwoQuotientKernelMap {G : Type*} [Group G] {D : Subgroup G} [D.Normal]
    (K : Subgroup (WreathTwo G)) :
    ((wreathTwoMap (QuotientGroup.mk' D)).comp K.subtype).ker →* D × D := by
  let f := (wreathTwoMap (QuotientGroup.mk' D)).comp K.subtype
  let v := K.subtype.comp f.ker.subtype
  have hv (x : f.ker) : wreathTwoMap (QuotientGroup.mk' D) (v x) = 1 :=
    MonoidHom.mem_ker.mp x.property
  have hr (x : f.ker) : (v x).right = 1 := congrArg SemidirectProduct.right (hv x)
  have hl (x : f.ker) : (v x).left.1 ∈ D ∧ (v x).left.2 ∈ D :=
    ⟨(QuotientGroup.eq_one_iff _).mp (congrArg (fun z : WreathTwo (G ⧸ D) => z.left.1) (hv x)),
      (QuotientGroup.eq_one_iff _).mp (congrArg (fun z : WreathTwo (G ⧸ D) => z.left.2) (hv x))⟩
  refine
    { toFun := fun x => (⟨(v x).left.1, (hl x).1⟩, ⟨(v x).left.2, (hl x).2⟩)
      map_one' := rfl
      map_mul' := ?_ }
  intro x y
  have hxy : (v (x * y)).left = (v x).left * (v y).left := by
    rw [map_mul, SemidirectProduct.mul_def, hr x, map_one, MulAut.one_apply]
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (Subtype.ext (congrArg Prod.snd hxy))

private theorem wreathTwoQuotientKernelMap_injective {G : Type*} [Group G]
    {D : Subgroup G} [D.Normal] (K : Subgroup (WreathTwo G)) :
    Function.Injective (wreathTwoQuotientKernelMap (D := D) K) := by
  let f := (wreathTwoMap (QuotientGroup.mk' D)).comp K.subtype
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply SemidirectProduct.ext
  · exact Prod.ext
      (congrArg (fun z : D × D => (z.1 : G)) h)
      (congrArg (fun z : D × D => (z.2 : G)) h)
  · have hx : f x.val = 1 := MonoidHom.mem_ker.mp x.property
    have hy : f y.val = 1 := MonoidHom.mem_ker.mp y.property
    exact (congrArg SemidirectProduct.right hx).trans (congrArg SemidirectProduct.right hy).symm

/-- If the subgroups of an index-two normal subgroup of the base group
have rank at most `d`, the subgroups of the wreath product have rank
at most `2*d+2`. -/
theorem rank_subgroup_wreathTwo_le_twice_add_two {G : Type*} [Group G] [Finite G] {d : ℕ}
    (D : Subgroup G) [D.Normal] (hD : D.index ≤ 2)
    (hd : ∀ T : Subgroup D, Group.rank T ≤ d) (K : Subgroup (WreathTwo G)) :
    Group.rank K ≤ 2 * d + 2 := by
  let f := (wreathTwoMap (QuotientGroup.mk' D)).comp K.subtype
  have hQ : Nat.card (G ⧸ D) ≤ 2 := D.index_eq_card ▸ hD
  have hr : Group.rank f.range ≤ 2 := rank_subgroup_wreathTwo_le_two_of_card_le_two hQ f.range
  have hk : Group.rank f.ker ≤ 2 * d :=
    rank_le_twice_of_injective_prod hd (wreathTwoQuotientKernelMap K)
      (wreathTwoQuotientKernelMap_injective K)
  exact (rank_le_rank_ker_add_rank_range f).trans (Nat.add_le_add hk hr)

end Erdos1160

/-- info: 'Erdos1160.rank_subgroup_wreathTwo_le_twice_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_subgroup_wreathTwo_le_twice_add_two

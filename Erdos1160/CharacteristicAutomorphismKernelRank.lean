module

public import Erdos1160.CharacteristicAutomorphismKernel
public import Mathlib.GroupTheory.Rank

/-!
# Kernel automorphisms determined by quotient generators
-/

@[expose] public section

namespace Erdos1160

/-- An automorphism fixing a characteristic subgroup and its quotient
pointwise is determined by its displacements on lifts of quotient generators. -/
theorem card_ker_characteristicSubgroupQuotientMulAut_le_pow_rank
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Characteristic] :
    Nat.card (characteristicSubgroupQuotientMulAut N).ker ≤
      Nat.card N ^ Group.rank (G ⧸ N) := by
  classical
  let π := QuotientGroup.mk' N
  let K := (characteristicSubgroupQuotientMulAut N).ker
  obtain ⟨Y, hY, hgen⟩ := Group.rank_spec (G ⧸ N)
  choose lift hlift using fun y : Y => QuotientGroup.mk'_surjective N (y : G ⧸ N)
  have hfixN (a : K) (n : N) : (a : MulAut G) n = (n : G) := by
    have h := congrArg Prod.fst (MonoidHom.mem_ker.mp a.property)
    exact congrArg Subtype.val (DFunLike.congr_fun h n)
  have hfixQ (a : K) (x : G) : (↑((a : MulAut G) x) : G ⧸ N) = x := by
    have h := congrArg Prod.snd (MonoidHom.mem_ker.mp a.property)
    exact DFunLike.congr_fun h (QuotientGroup.mk x)
  let encode (a : K) (y : Y) : N :=
    ⟨(a : MulAut G) (lift y) / lift y, QuotientGroup.eq_iff_div_mem.mp (hfixQ a (lift y))⟩
  have hinj : Function.Injective encode := by
    intro a b hab
    let D := (a : MulAut G).toMonoidHom.eqLocus (b : MulAut G).toMonoidHom
    have hN : N ≤ D := by
      intro n hn
      exact (hfixN a ⟨n, hn⟩).trans (hfixN b ⟨n, hn⟩).symm
    have hmark (y : Y) : lift y ∈ D := by
      have h := congrArg (fun f : Y → N => (f y : G)) hab
      change (a : MulAut G) (lift y) / lift y = (b : MulAut G) (lift y) / lift y at h
      change (a : MulAut G) (lift y) = (b : MulAut G) (lift y)
      exact (div_mul_cancel _ _).symm.trans
        ((congrArg (fun x : G => x * lift y) h).trans (div_mul_cancel _ _))
    have hmap : D.map π = ⊤ := by
      apply top_unique
      rw [← hgen, Subgroup.closure_le]
      intro q hq
      let y : Y := ⟨q, hq⟩
      exact ⟨lift y, hmark y, hlift y⟩
    have hker : π.ker ≤ D := by
      dsimp only [π]
      rwa [QuotientGroup.ker_mk']
    have hD : D = ⊤ := by
      rw [← Subgroup.comap_map_eq_self hker, hmap, Subgroup.comap_top]
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    exact show x ∈ D from hD ▸ Subgroup.mem_top x
  have hYcard : Nat.card Y = Group.rank (G ⧸ N) := by
    simpa [Nat.card_eq_fintype_card] using hY
  calc
    Nat.card K ≤ Nat.card (Y → N) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card N ^ Group.rank (G ⧸ N) := by rw [Nat.card_fun, hYcard]

end Erdos1160

/-- info: 'Erdos1160.card_ker_characteristicSubgroupQuotientMulAut_le_pow_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_ker_characteristicSubgroupQuotientMulAut_le_pow_rank

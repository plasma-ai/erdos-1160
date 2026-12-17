module

public import Erdos1160.HigmanAlignedThirdLayerIntrinsic
public import Erdos1160.ThirdLayerSpanningRankOnePencil

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- A central elementary third layer of order four with a spanning commutator
pairing whose scalar projections have rank at most one. -/
def HasCentralThirdLayerFourSpanningRankOne (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV (x : G) : V :=
    Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  K ≤ center G ∧
    ∃ (e : K ≃* Multiplicative (Fin 2 → ZMod 2))
      (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] (Fin 2 → ZMod 2)),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) ∧
      (∀ l : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2, Module.finrank (ZMod 2) (c.flip.compr₂ l).range ≤ 1) ∧
      Submodule.span (ZMod 2) (Set.range (fun p : W × V => c p.1 p.2)) = ⊤

private theorem exists_alignedFourChart_of_spanning_rankOne {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (h : HasCentralThirdLayerFourSpanningRankOne G) :
    ∃ hk' : 2 ≤ k, HasAlignedFourChart d hk' G := by
  obtain ⟨hcent, e, c, hc, hr, hs⟩ := h
  let φ := (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))).subtype.comp e.symm.toMonoidHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.symm.injective
  obtain ⟨a, ha, b, hb, hfac⟩ := thirdLayer_spanning_rankOne_pencil φ hφ c hc hr hs
  exact exists_alignedFourChart_of_pairing hd hk hcent e c a b hc ha hb hfac

private theorem two_le_rank_of_spanning_rankOne {G : FiniteGrp.{0}}
    (h : HasCentralThirdLayerFourSpanningRankOne G) : 2 ≤ Group.rank G := by
  by_contra! hr
  obtain ⟨S, hS, hgen⟩ := Group.rank_spec G
  obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (hS.trans_le (by omega))
  have hz : zpowers a = ⊤ := by
    apply top_unique
    rw [← hgen, closure_le]
    intro y hy
    rw [Finset.mem_singleton.mp (ha hy)]
    exact mem_zpowers a
  let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, hz⟩
  let : CommGroup G := IsCyclic.commGroup
  obtain ⟨_, e, c, hc, _, hs⟩ := h
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hn (w : ExponentTwoLayerSpace R) (v : ExponentTwoLayerSpace (⊤ : Subgroup G)) : c w v = 0 := by
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (K.subgroupOf R) w.toMul
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) v.toMul
    have hyw := congrArg Additive.ofMul hy
    have hxv := congrArg Additive.ofMul hx
    have hcomm := hc y x.val
    rw [show ⁅(y : G), (x : G)⁆ = 1 from (Commute.all _ _).commutator_eq] at hcomm
    change ((e.symm (Multiplicative.ofAdd
      (c (Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y))
        (Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) x))))) : G) = 1 at hcomm
    rw [hyw, hxv] at hcomm
    apply Multiplicative.ofAdd.injective
    apply e.symm.injective
    rw [ofAdd_zero, map_one]
    exact Subtype.ext hcomm
  have hBot : Submodule.span (ZMod 2)
      (Set.range (fun p : ExponentTwoLayerSpace R × ExponentTwoLayerSpace (⊤ : Subgroup G) => c p.1 p.2)) ≤ ⊥ := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨w, v⟩, rfl⟩
    change c w v ∈ (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2))
    rw [hn w v]
    exact Submodule.zero_mem _
  exact not_le_of_gt bot_lt_top (hs ▸ hBot)

/-- A spanning rank-one commutator needs at least two generators and two
second-layer coordinates. -/
theorem rank_bounds_of_centralThirdLayerFourSpanningRankOne {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerFourSpanningRankOne G) :
    2 ≤ Group.rank G ∧ Group.rank G + 4 ≤ n := by
  let d := Group.rank G
  let k := n - d - 2
  have hK := thirdLayer_card_of_two_coordinates h.2.choose
  have hd : d + 2 ≤ n := rank_add_two_le_of_thirdLayer hG hK
  have hs : (2 + k) + d = n := by
    dsimp [k]
    omega
  have hG' : Nat.card G = 2 ^ ((2 + k) + d) := hG.trans (congrArg (2 ^ ·) hs.symm)
  obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  obtain ⟨h2k, _⟩ := exists_alignedFourChart_of_spanning_rankOne hv hw h
  exact ⟨two_le_rank_of_spanning_rankOne h, by omega⟩

/-- Count the actual groups with a spanning rank-one pencil by choosing the
same active generator for the two scalar projections. -/
theorem gWith_centralThirdLayerFourSpanningRankOne_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (fun G => Group.rank G = d ∧ HasCentralThirdLayerFourSpanningRankOne G) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2) := by
  let n := 2 ^ ((2 + k) + d)
  let P (G : FiniteGrp.{0}) := Group.rank G = d ∧ HasCentralThirdLayerFourSpanningRankOne G
  have hcover : classesWith P n ⊆ classesWith (HasAlignedFourChart d hk) n := by
    rintro _ ⟨G, ⟨hcard, hRank, hp⟩, rfl⟩
    have hK := thirdLayer_card_of_two_coordinates hp.2.choose
    obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hcard hRank hK
    obtain ⟨_, hChart⟩ := exists_alignedFourChart_of_spanning_rankOne hv hw hp
    exact ⟨G, ⟨hcard, hChart⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ n)).trans (gWith_alignedFourChart_le hd hk)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerFourSpanningRankOne_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerFourSpanningRankOne_le

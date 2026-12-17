module

public import Erdos1160.InductiveComplementedKernelSum
public import Erdos1160.CoprimeCommutatorSplit
import Erdos1160.CoprimeComplementConjugacy
import Mathlib.GroupTheory.SchurZassenhaus

/-! # Complementing a minimal normal binary subgroup by an odd action -/

public section

open scoped IsMulCommutative Pointwise

namespace Erdos1160

private theorem exists_coprime_complement_in_preimage {G : Type*} [Group G] [Finite G]
    (K H : Subgroup G) [K.Normal] [H.Normal] [IsMulCommutative K] (hKH : K ≤ H)
    (hcop : Nat.Coprime (Nat.card K) (K.relIndex H)) :
    ∃ R : Subgroup G, K ⊔ R = H ∧ Nat.card R = K.relIndex H ∧
      Subgroup.normalizer (R : Set G) ⊔ H = ⊤ := by
  let K' := K.subgroupOf H
  have hcard : Nat.card K' = Nat.card K := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
  have hcop' : Nat.Coprime (Nat.card K') K'.index := by rwa [hcard]
  obtain ⟨R,hR⟩ := Subgroup.exists_right_complement'_of_coprime hcop'
  have hr : Nat.card R = K.relIndex H := hR.symm.index_eq_card.symm
  have h := congrArg (fun S : Subgroup H => S.map H.subtype) hR.sup_eq_top
  rw [Subgroup.map_sup, show K'.map H.subtype = K by
    rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hKH], Subgroup.map_top, Subgroup.range_subtype] at h
  refine ⟨R.map H.subtype,h,(Subgroup.card_map_of_injective H.subtype_injective).trans hr,?_⟩
  exact normalizer_sup_eq_top_of_coprime_complement K H R hR (hR.symm.index_eq_card ▸ hcop')

/-- A normal preimage of coprime index supplies a complement to a minimal normal
abelian subgroup whenever its action on that subgroup is nontrivial. -/
theorem exists_complement_of_noncentral_coprime_preimage
    {G : Type*} [Group G] [Finite G] (K H : Subgroup G) [K.Normal] [H.Normal]
    [IsMulCommutative K] (hKH : K ≤ H) (hcop : Nat.Coprime (Nat.card K) (K.relIndex H))
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ K → M = ⊥ ∨ M = K)
    (hnc : ¬ H ≤ Subgroup.centralizer (K : Set G)) :
    ∃ R : Subgroup G, K.IsComplement' R := by
  obtain ⟨R,hKR,hR,hN⟩ := exists_coprime_complement_in_preimage K H hKH hcop
  have hD : ⁅H,K⁆ = K :=
    (hmin _ inferInstance (Subgroup.commutator_le_right H K)).resolve_left
      (fun h => hnc (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h))
  exact ⟨Subgroup.normalizer (R : Set G),
    hD ▸ coprime_commutator_complement_normalizer K H R hKR (hR.symm ▸ hcop) hN⟩

/-- A normal preimage of odd prime-power order modulo a minimal normal abelian
2-subgroup supplies a complement whenever its action on that subgroup is nontrivial. -/
theorem exists_complement_of_noncentral_odd_prime_power_preimage
    {G : Type*} [Group G] [Finite G] {p r a : ℕ} [Fact p.Prime]
    (K H : Subgroup G) [K.Normal] [H.Normal] [IsMulCommutative K] (hKH : K ≤ H)
    (hK : Nat.card K = 2^r) (hindex : K.relIndex H = p^a) (hp2 : p ≠ 2)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ K → M = ⊥ ∨ M = K)
    (hnc : ¬ H ≤ Subgroup.centralizer (K : Set G)) :
    ∃ R : Subgroup G, K.IsComplement' R := by
  apply exists_complement_of_noncentral_coprime_preimage K H hKH _ hmin hnc
  rw [hK,hindex]
  exact ((Nat.coprime_two_left.mpr ((Fact.out : p.Prime).odd_of_ne_two hp2)).pow_left r).pow_right a

/-- Outside the counted split family, every normal preimage of odd order
modulo the minimal normal binary subgroup centralizes that subgroup. -/
theorem le_centralizer_of_odd_preimage_outside_complementedBinaryKernelWindow
    {G : FiniteGrp.{0}} {r m : ℕ}
    (K H : Subgroup G) [K.Normal] [H.Normal] [IsMulCommutative K] (hKH : K ≤ H)
    (hK : Nat.card K = 2^r) (hodd : Odd (K.relIndex H))
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ K → M = ⊥ ∨ M = K)
    (hr : 55 ≤ r) (hrm : 5*r ≤ m) (hout : ¬ HasComplementedBinaryKernelInWindow m G) :
    H ≤ Subgroup.centralizer (K : Set G) := by
  by_contra hnc
  have hcop : Nat.Coprime (Nat.card K) (K.relIndex H) :=
    hK.symm ▸ (Nat.coprime_two_left.mpr hodd).pow_left r
  obtain ⟨R,hR⟩ := exists_complement_of_noncentral_coprime_preimage K H hKH hcop hmin hnc
  exact hout ⟨r,hr,hrm,K,R,inferInstance,hK,hR⟩

/-- Outside the counted split family, an odd prime-power preimage
centralizes the minimal normal binary subgroup. -/
theorem le_centralizer_of_outside_complementedBinaryKernelWindow
    {G : FiniteGrp.{0}} {p r a m : ℕ} [Fact p.Prime]
    (K H : Subgroup G) [K.Normal] [H.Normal] [IsMulCommutative K] (hKH : K ≤ H)
    (hK : Nat.card K = 2^r) (hindex : K.relIndex H = p^a) (hp2 : p ≠ 2)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ K → M = ⊥ ∨ M = K)
    (hr : 55 ≤ r) (hrm : 5*r ≤ m) (hout : ¬ HasComplementedBinaryKernelInWindow m G) :
    H ≤ Subgroup.centralizer (K : Set G) :=
  le_centralizer_of_odd_preimage_outside_complementedBinaryKernelWindow K H hKH hK
    (hindex.symm ▸ ((Fact.out : p.Prime).odd_of_ne_two hp2).pow) hmin hr hrm hout

/-- In the same residual family, an odd normal subgroup of the quotient by
the binary subgroup lifts to a normal odd subgroup of the ambient group. -/
theorem exists_normal_odd_factor_outside_complementedBinaryKernelWindow
    {G : FiniteGrp.{0}} {r m : ℕ}
    (K H : Subgroup G) [K.Normal] [H.Normal] [IsMulCommutative K] (hKH : K ≤ H)
    (hK : Nat.card K = 2^r) (hodd : Odd (K.relIndex H))
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ K → M = ⊥ ∨ M = K)
    (hr : 55 ≤ r) (hrm : 5*r ≤ m) (hout : ¬ HasComplementedBinaryKernelInWindow m G) :
    ∃ R : Subgroup G, R.Normal ∧ K ⊔ R = H ∧ Nat.card R = K.relIndex H := by
  have hcop : Nat.Coprime (Nat.card K) (K.relIndex H) :=
    hK.symm ▸ (Nat.coprime_two_left.mpr hodd).pow_left r
  obtain ⟨R,hKR,hR,hN⟩ := exists_coprime_complement_in_preimage K H hKH hcop
  have hcentral := le_centralizer_of_odd_preimage_outside_complementedBinaryKernelWindow
    K H hKH hK hodd hmin hr hrm hout
  have hRle : R ≤ H := hKR ▸ le_sup_right
  have hKcentral : K ≤ Subgroup.centralizer (R : Set G) := by
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    exact (Subgroup.mem_centralizer_iff.mp (hcentral (hRle hy)) x hx).symm
  have hHnormalizer : H ≤ Subgroup.normalizer (R : Set G) := hKR ▸
    sup_le (hKcentral.trans (Subgroup.centralizer_le_normalizer _)) Subgroup.le_normalizer
  rw [sup_of_le_left hHnormalizer] at hN
  exact ⟨R,Subgroup.normalizer_eq_top_iff.mp hN,hKR,hR⟩

/-- Each normal odd subgroup of the actual quotient lifts with the same
order outside the counted complemented-kernel family. -/
theorem exists_normal_odd_lift_outside_complementedBinaryKernelWindow
    {G : FiniteGrp.{0}} {r m : ℕ} (K : Subgroup G) [K.Normal] [IsMulCommutative K]
    (B : Subgroup (G ⧸ K)) [B.Normal] (hK : Nat.card K = 2^r) (hodd : Odd (Nat.card B))
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ K → M = ⊥ ∨ M = K)
    (hr : 55 ≤ r) (hrm : 5*r ≤ m) (hout : ¬ HasComplementedBinaryKernelInWindow m G) :
    ∃ R : Subgroup G, R.Normal ∧ R.map (QuotientGroup.mk' K) = B ∧ Nat.card R = Nat.card B := by
  let π := QuotientGroup.mk' K
  let H := B.comap π
  have hKH : K ≤ H := fun x hx => by
    change π x ∈ B
    rw [show π x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact B.one_mem
  let f : H →* B := (π.comp H.subtype).codRestrict B fun x => x.property
  have hker : f.ker = K.subgroupOf H := by
    ext x
    change (f x = 1) ↔ (x : G) ∈ K
    rw [← Subtype.coe_inj]
    exact QuotientGroup.eq_one_iff _
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective K (b : G ⧸ K)
    have hxH : x ∈ H := by
      change π x ∈ B
      exact hx.symm ▸ b.property
    exact ⟨⟨x,hxH⟩,Subtype.ext hx⟩
  have hi : K.relIndex H = Nat.card B := by
    change (K.subgroupOf H).index = _
    rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top]
  obtain ⟨R,hR,hKR,hcard⟩ := exists_normal_odd_factor_outside_complementedBinaryKernelWindow K H hKH
    hK (hi.symm ▸ hodd) hmin hr hrm hout
  have htop : K.map π = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, show π.ker = K from QuotientGroup.ker_mk' K]
  have hmap := congrArg (fun T : Subgroup G => T.map π) hKR
  rw [Subgroup.map_sup, htop, bot_sup_eq,
    show H.map π = B from Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) B] at hmap
  exact ⟨R,hR,hmap,hcard.trans hi⟩

end Erdos1160

/-- info: 'Erdos1160.le_centralizer_of_outside_complementedBinaryKernelWindow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.le_centralizer_of_outside_complementedBinaryKernelWindow

/-- info: 'Erdos1160.exists_normal_odd_factor_outside_complementedBinaryKernelWindow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_odd_factor_outside_complementedBinaryKernelWindow

/-- info: 'Erdos1160.exists_normal_odd_lift_outside_complementedBinaryKernelWindow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_odd_lift_outside_complementedBinaryKernelWindow

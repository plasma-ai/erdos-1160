module

public import Erdos1160.HigmanSimsDecomposableHeightBudget
public import Erdos1160.HigmanSimsPrescribedChart
import Erdos1160.HigmanSimsVariableWedgeLeastCore

/-!
# Mixed positions omitted by a strictly growing Sims flag
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Every positive core index is the later endpoint of at least one
defining pair in a prescribed chart. -/
theorem SimsPrescribedChart.exists_later_of_pos {G : Type*} [Group G] [Finite G]
    {S : SimsPrescribedFirstSecond G} (C : SimsPrescribedChart S)
    (i : Fin S.flag.length) (hi : 0 < i.val) : ∃ j, C.sites.b j = i := by
  let : Module.Finite (ZMod 2) (OrdinaryLeadingSpace G) := Module.Finite.of_basis S.basis
  have h := Submodule.finrank_lt_finrank_of_lt (S.isFlag.bracketPrefix_lt_succ i hi)
  have hp : 0 < Module.finrank (ZMod 2) (SimsBracketBlock S.pairing S.flag i.val) := by
    rw [finrank_simsBracketBlock]
    omega
  let p : SimsDefiningIndex S.pairing S.flag := ⟨i,⟨0,hp⟩⟩
  exact ⟨C.order p,C.later p⟩

/-- Each distinct pair of positive core indices certifies an omitted
mixed position, independently of the second and third radix exponents. -/
theorem SimsCurrentSites.card_mixed_add_flag_pairs_le {n s : ℕ} {L : SimsWeightChartLayout n 1}
    (P : SimsCurrentSites L s) (h : ∀ i : Fin s, 0 < i.val → ∃ j, P.b j = i) :
    Nat.card P.Mixed+(s-1).choose 2 ≤ s*L.layerSize 2 := by
  classical
  let next (i : Fin (s-1)) : Fin s := ⟨i.val+1,by have := i.isLt; omega⟩
  have hnext (i : Fin (s-1)) : ∃ j, P.b j = next i := h _ (Nat.succ_pos _)
  choose pos hpos using hnext
  let omitted := (simsSelectedThirdPositions P.b)ᶜ
  let code (p : SimsLeadingPair (s-1)) : omitted :=
    ⟨finProdFinEquiv (pos p.val.1,next p.val.2),by
      simp only [omitted,Finset.mem_compl,simsSelectedThirdPositions,Finset.mem_filter,
        Finset.mem_univ,true_and,Equiv.symm_apply_apply,hpos,not_le]
      exact Nat.succ_lt_succ p.property⟩
  have hn : Function.Injective next := fun i j h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  have hinj : Function.Injective code := by
    intro u v he
    have hpair := finProdFinEquiv.injective (congrArg Subtype.val he)
    have hfirst := congrArg P.b (congrArg Prod.fst hpair)
    change P.b (pos u.val.1)=P.b (pos v.val.1) at hfirst
    rw [hpos,hpos] at hfirst
    exact Subtype.ext (Prod.ext (hn hfirst) (hn (congrArg Prod.snd hpair)))
  have hcard := Fintype.card_le_of_injective code hinj
  have hpaircard : Fintype.card (SimsLeadingPair (s-1)) = (s-1).choose 2 := by
    simp only [SimsLeadingPair,Fintype.card_subtype,Fintype.card_product_filter_lt,Fintype.card_fin]
  rw [hpaircard] at hcard
  dsimp only [omitted] at hcard
  rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin] at hcard
  have htotal := Finset.card_le_univ (simsSelectedThirdPositions P.b)
  rw [Fintype.card_fin] at htotal
  rw [P.card_mixed,Nat.mul_comm s]
  omega

/-- A prescribed chart saves one mixed position for each pair of positive
core indices. -/
theorem SimsPrescribedChart.card_mixed_add_flag_pairs_le {G : Type*} [Group G] [Finite G]
    {S : SimsPrescribedFirstSecond G} (C : SimsPrescribedChart S) :
    Nat.card C.sites.Mixed+(S.flag.length-1).choose 2 ≤ S.flag.length*C.layout.layerSize 2 :=
  C.sites.card_mixed_add_flag_pairs_le C.exists_later_of_pos

private theorem transfer_mixed_count {n n' s s' : ℕ} {L : SimsWeightChartLayout n 1}
    {L' : SimsWeightChartLayout n' 1} {P : SimsCurrentSites L s} {P' : SimsCurrentSites L' s'}
    (hn : n=n') (hL : HEq L L') (hs : s=s') (hP : HEq P P')
    (h : Nat.card P'.Mixed+(s'-1).choose 2 ≤ s'*L'.layerSize 2) :
    Nat.card P.Mixed+(s-1).choose 2 ≤ s*L.layerSize 2 := by
  subst n'
  obtain rfl := eq_of_heq hL
  subst s'
  obtain rfl := eq_of_heq hP
  exact h

/-- The selected-site saving survives passage to the outer profile used
in the group count. -/
theorem SimsPrescribedChart.exists_outerProfile_with_flag_pairs {m d c : ℕ} {G : Type*} [Group G] [Finite G]
    {S : SimsPrescribedFirstSecond G} (C : SimsPrescribedChart S) (hcard : Nat.card G = 2^m)
    (hd : Group.rank G = d) (hw : ∀ p, C.layout.weight p ≤ c) :
    ∃ (P : SimsOuterProfile m d c) (_W : P.Witness G), P.coreSize = S.flag.length ∧
      Nat.card P.sites.Mixed+(P.coreSize-1).choose 2 ≤ P.coreSize*P.layout.layerSize 2 := by
  obtain ⟨P,W,hn,hL,hs,hP,_⟩ := C.exists_outerProfile hcard hd hw
  exact ⟨P,W,hs,transfer_mixed_count hn hL hs hP C.card_mixed_add_flag_pairs_le⟩

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsPrescribedChart.card_mixed_add_flag_pairs_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsPrescribedChart.card_mixed_add_flag_pairs_le

module

public import Erdos1160.MarkedOrbitPresentationCount
public import Erdos1160.Order12960OrbitProfileBudget
public import Erdos1160.Order12960IndexFortyMark
public import Erdos1160.Order12960MarkedOrbitPartner

/-! # The index-forty marked family of groups of order 12960 -/

@[expose] public section

open Subgroup MulAction Equiv

namespace Erdos1160.Order12960

local notation "E" => Multiplicative (Fin 3 → ZMod 3)
local notation "A" => alternatingGroup (Fin 4)

theorem gWith_hasIndexFortyMark_le :
    gWith HasIndexFortyMark 12960 ≤ 1161508619548122312380923414540455936 := by
  classical
  let I := {ρ : A →* MulAut E // kleinFourFixedSubgroup ρ = ⊥}
  let (ρ : A →* MulAut E) : Finite (E ⋊[ρ] A) := Finite.of_equiv (E × A) SemidirectProduct.equivProd.symm
  let B (i : I) : FiniteGrp.{0} := FiniteGrp.of (E ⋊[i.val] A)
  have he : Nat.card E = 27 := by rw [Nat.card_congr Multiplicative.toAdd,Nat.card_fun,Nat.card_zmod,Nat.card_fin]; decide
  have hA : Nat.card A = 12 := by rw [nat_card_alternatingGroup,Nat.card_fin]; decide
  have hb (i : I) : Nat.card (B i) = 324 := by
    change Nat.card (E ⋊[i.val] A) = 324
    rw [SemidirectProduct.card,he,hA]
  have hcube (x : E) : x^3 = 1 := by
    apply Multiplicative.toAdd.injective
    change (3 : ℕ) • x.toAdd = 0
    ext j
    change (3 : ℕ) • x.toAdd j = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  apply le_trans _ stabilizer_profile_mover_budget
  apply gWith_le_presented_orbit_models (P := HasIndexFortyMark) (n := 12960) (h := 324)
    (d := 40) (fixed := 1) B hb (fun i => Σ j, ProfileTag i.val j)
    (fun i => profileRep i.val) (fun i => profileWords i.val)
    (fun i => card_profileWords_le i.val he hcube (hb i) i.property)
  intro G hg hm
  obtain ⟨hs,H,R,hmax,hh,_,_,hc⟩ := hm
  let : IsSimpleGroup G := hs
  obtain ⟨ρ,⟨e⟩⟩ := elementary_split_of_four_sylows hg H hmax hh hc
  let i : I := ⟨ρ,klein_fixed_eq_bot_of_maximal hg H hmax hh he ρ e.symm⟩
  refine ⟨H,⟨i,⟨e.symm⟩⟩,?_⟩
  intro j m
  exact exists_marked_orbit_partner hg H hmax hh hc he j.val m

end Erdos1160.Order12960

/-- info: 'Erdos1160.Order12960.gWith_hasIndexFortyMark_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12960.gWith_hasIndexFortyMark_le

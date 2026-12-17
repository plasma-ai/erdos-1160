module

public import Erdos1160.CayleyTwentyOneCertificate
public import Erdos1160.CayleyTwentyOneColorInvariance
public import Erdos1160.CayleyTwentyOneCycle
public import Erdos1160.CayleyTwentyOneHeawood
public import Erdos1160.OddTwentyOneCayleyTransfer
public import Erdos1160.OddTwentyOneSymmetricOrbit
public import Erdos1160.OddTwentyOneSylowSevenRemainder
public import Erdos1160.OrderTwentyOneTableModel

import Erdos1160.OddTwentyOneHall
import Erdos1160.SolvableOddCoreQuotient
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.Complement

/-!
# The binary exponent of nonsolvable core-free groups of odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

open Equiv MulAction
open scoped Pointwise

local instance oddTwentyOneCayleyCoreBoundPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddTwentyOneCayleyCoreBoundPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private def IsCayley21ProperBlock (c : ℕ) (B : List (Fin 21)) : Prop :=
  0 ∈ B ∧ (∃ i : Fin 21, i ∈ B ∧ i ≠ 0) ∧ (∃ j : Fin 21, j ∉ B) ∧
    (∀ i j : Fin 21, i ∈ B → j ∈ B → orderTwentyOneMul c i j ∈ B)

private instance (c : ℕ) (B : List (Fin 21)) : Decidable (IsCayley21ProperBlock c B) := by
  unfold IsCayley21ProperBlock
  infer_instance

private theorem cayley21Blocks_proper {c : ℕ} {B : List (Fin 21)}
    (hc : c = 1 ∨ c = 2) (hB : B ∈ cayley21Blocks c) : IsCayley21ProperBlock c B := by
  have h : (cayley21Blocks c).all (fun D => decide (IsCayley21ProperBlock c D)) = true := by
    rcases hc with rfl | rfl
    · decide +kernel
    · decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h B hB)

private theorem orderTwentyOneMul_zero_right (c : ℕ) (i : Fin 21) :
    orderTwentyOneMul c i 0 = i := by
  apply Fin.ext
  change (i.val % 7 + c ^ (i.val / 7) * (0 % 7)) % 7 +
    7 * ((i.val / 7 + 0 / 7) % 3) = i.val
  have hdiv : i.val / 7 < 3 := by omega
  rw [Nat.zero_mod, mul_zero, add_zero, Nat.zero_div, add_zero,
    Nat.mod_mod, Nat.mod_eq_of_lt hdiv]
  exact Nat.mod_add_div i.val 7

private theorem no_cayley21ColorBlock_of_sylow_coatom
    {Q : Type*} [Group Q] [Finite Q] (P : Sylow 2 Q) (H : Subgroup Q)
    (e : Fin 21 ≃ H) (f : Q →* Perm (Fin 21)) (hmax : IsCoatom P.toSubgroup)
    (hfix : ∀ p : P.toSubgroup, f (p : Q) 0 = 0) {c : ℕ} {D : List (Fin 21)}
    (hc : c = 1 ∨ c = 2)
    (hAdj : ∀ g : Q, ∀ i j, cayley21Adj c D (f g i) (f g j) = cayley21Adj c D i j)
    (hleft : ∀ i j : Fin 21, f ((e i : H) : Q) j = orderTwentyOneMul c i j) :
    cayley21HasColorBlock c D ≠ true := by
  classical
  intro h
  obtain ⟨B, hB, hcolor⟩ := List.any_eq_true.mp h
  obtain ⟨hB0, ⟨b, hb, hb0⟩, ⟨a, ha⟩, hmul⟩ := cayley21Blocks_proper hc hB
  let : MulAction Q (Fin 21) := MulAction.compHom (Fin 21) f
  let S : Set (Fin 21) := {i | i ∈ B}
  let K := MulAction.stabilizer Q S
  have hK (g : Q) : g ∈ K ↔ ∀ i ∈ B, f g i ∈ B := by
    rw [MulAction.mem_stabilizer_set_iff_smul_set_subset S.toFinite]
    constructor
    · intro hs i hi
      exact hs (Set.smul_mem_smul_set hi)
    · intro hs i hi
      obtain ⟨j, hj, rfl⟩ := hi
      exact hs j hj
  have hP : P.toSubgroup ≤ K := by
    intro g hg
    apply (hK g).mpr
    intro i hi
    exact mem_cayley21ColorBlock_of_invariant hcolor (f g)
      (cayley21Colors_invariant (f g) (hAdj g) (hfix ⟨g, hg⟩) _) hi
  have hlt : P.toSubgroup < K := lt_of_le_of_ne hP fun heq => by
    have hg : ((e b : H) : Q) ∈ K := (hK _).mpr fun i hi => by rw [hleft]; exact hmul b i hb hi
    have hgb := hfix ⟨_, heq.symm ▸ hg⟩
    rw [hleft, orderTwentyOneMul_zero_right] at hgb
    exact hb0 hgb
  have htop := hmax.2 _ hlt
  have hga : ((e a : H) : Q) ∈ K := htop.symm ▸ Subgroup.mem_top _
  have hao := (hK _).mp hga 0 hB0
  rw [hleft, orderTwentyOneMul_zero_right] at hao
  exact ha hao

private theorem cayley21Adj_relabel {c : ℕ} {D E : List (Fin 21)}
    {p : Perm (Fin 21)} (hp : IsCayley21TableRelabel c p)
    (hE : ∀ d, d ∈ E ↔ d ∈ D.map p) (i j : Fin 21) :
    cayley21Adj c E (p i) (p j) = cayley21Adj c D i j := by
  rw [Bool.eq_iff_iff]
  simp only [cayley21Adj, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ((hE x).mp hx)
    exact ⟨d, hd, p.injective ((hp.2 i d).trans h)⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨p d, (hE _).mpr (List.mem_map.mpr ⟨d, hd, rfl⟩), (hp.2 i d).symm⟩

private theorem cayley21ConnectionSymmetric_relabel {c : ℕ} {D E : List (Fin 21)}
    {p : Perm (Fin 21)} (hp : IsCayley21TableRelabel c p)
    (hE : ∀ d, d ∈ E ↔ d ∈ D.map p)
    (hD : cayley21ConnectionSymmetric c D = true) : cayley21ConnectionSymmetric c E = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ((hE x).mp hx)
  obtain ⟨j, hj, hpij⟩ := List.any_eq_true.mp (List.all_eq_true.mp hD i hi)
  apply List.any_eq_true.mpr
  refine ⟨p j, (hE _).mpr (List.mem_map.mpr ⟨j, hj, rfl⟩), beq_iff_eq.mpr ?_⟩
  rw [← hp.2, beq_iff_eq.mp hpij, hp.1]

/-- A nonsolvable core-free group of odd part twenty-one has binary exponent
at most four. The larger exponents would require a primitive sparse Cayley
digraph with a larger rooted automorphism group. -/
theorem binary_exponent_le_four_of_nonsolvable_odd_twenty_one_core_free
    {Q : Type*} [Group Q] [Finite Q] {u : ℕ} (hQ : Nat.card Q = 2 ^ u * 21)
    (hNS : ¬ Group.IsSolvable Q)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) : u ≤ 4 := by
  by_contra! hu
  let P : Sylow 2 Q := Classical.choice inferInstance
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P hQ (by decide)).1
  have hmax := isCoatom_sylow_two_of_nonsolvable_odd_twenty_one P hQ hu hNS hcore
  obtain ⟨H, hH⟩ := exists_subgroup_card_twenty_one_of_card_two_pow_mul_twenty_one hQ
  have hHP : H.IsComplement' P.toSubgroup := Subgroup.isComplement'_of_coprime
    (by rw [hH, hP, hQ, mul_comm])
    (by rw [hH, hP]; exact (by decide : Nat.Coprime 21 2).pow_right _)
  obtain ⟨c, hc, e, hzero, he⟩ := exists_orderTwentyOne_table_equiv H hH
  obtain ⟨x, hx, hsmall⟩ := exists_odd_twenty_one_directed_two_or_symmetric_four P hQ hu hNS hcore
  obtain ⟨D₀, hD₀, hlen₀, f₀, hf₀, hfix₀, hAdj₀, hleft₀, hsym₀⟩ :=
    exists_small_cayley_action_with_transpose_of_odd_twenty_one
      P H hHP e (orderTwentyOneMul c) he hzero hcore x hx
  obtain ⟨D, hD, hlen, hcan, p, hp, hpD⟩ := exists_cayley21_canonical_connection hc hD₀
  let f := p.permCongrHom.toMonoidHom.comp f₀
  let e' := p.symm.trans e
  have hf : Function.Injective f := p.permCongrHom.injective.comp hf₀
  have hcomp (g : Q) (i : Fin 21) : f g (p i) = p (f₀ g i) := by
    change p (f₀ g (p.symm (p i))) = _
    rw [p.symm_apply_apply]
  have hfix (g : P.toSubgroup) : f (g : Q) 0 = 0 := by
    simpa only [hp.1, hfix₀ g] using hcomp (g : Q) (0 : Fin 21)
  have hAdj' (g : Q) (i j : Fin 21) : cayley21Adj c D (f g i) (f g j) = cayley21Adj c D i j := by
    obtain ⟨i, rfl⟩ := p.surjective i
    obtain ⟨j, rfl⟩ := p.surjective j
    rw [hcomp g i, hcomp g j, cayley21Adj_relabel hp hpD (f₀ g i) (f₀ g j),
      cayley21Adj_relabel hp hpD i j]
    exact hAdj₀ g i j
  have hleft (i j : Fin 21) : f ((e' i : H) : Q) j = orderTwentyOneMul c i j := by
    obtain ⟨i, rfl⟩ := p.surjective i
    obtain ⟨j, rfl⟩ := p.surjective j
    change f ((e (p.symm (p i)) : H) : Q) (p j) = orderTwentyOneMul c (p i) (p j)
    rw [p.symm_apply_apply, hcomp, hleft₀, hp.2]
  have hk : D.length = 2 ∨ D.length = 4 := by
    rw [hlen, hlen₀]
    exact Or.imp_right And.left hsmall
  have hshape : ((D.length == 2) || cayley21ConnectionSymmetric c D) = true := by
    rcases hsmall with htwo | ⟨_, hsym⟩
    · simp [hlen, hlen₀, htwo]
    · rw [Bool.or_eq_true]
      exact Or.inr (cayley21ConnectionSymmetric_relabel hp hpD (hsym₀ hsym))
  have hRoot (adj : Fin 21 → Fin 21 → Bool)
      (hAut : ∀ g : Q, ∀ i j, adj (f g i) (f g j) = adj i j)
      (hCap : Nat.card (Cayley21RootedAut adj) ≤ 16) : False := by
    let : Finite (Cayley21RootedAut adj) := by
      unfold Cayley21RootedAut
      infer_instance
    let i (p : P.toSubgroup) : Cayley21RootedAut adj := ⟨f (p : Q), hfix p, hAut (p : Q)⟩
    have hi : Function.Injective i := fun p q h => Subtype.ext (hf (congrArg Subtype.val h))
    have hcard := (Nat.card_le_card_of_injective i hi).trans hCap
    rw [hP] at hcard
    have h5 : (2 : ℕ) ^ 5 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu
    exact (by decide : ¬ (2 : ℕ) ^ 5 ≤ 16) (h5.trans hcard)
  rcases cayley21_classify hc hk hD rfl hcan hshape with hCycle | hHeawood | hBlock
  · obtain ⟨rfl, rfl⟩ : c = 1 ∧ D = [13, 15] := by
      simpa only [cayley21IsCycle, Bool.and_eq_true, beq_iff_eq] using hCycle
    exact hRoot _ hAdj' (card_cayley21Cycle_rootedAut_le.trans (by decide))
  · obtain ⟨rfl, rfl⟩ : c = 2 ∧ D = [7, 12, 14, 15] := by
      simpa only [cayley21IsHeawood, Bool.and_eq_true, beq_iff_eq] using hHeawood
    exact hRoot _ hAdj' card_cayley21Heawood_rootedAut_le
  · exact no_cayley21ColorBlock_of_sylow_coatom P H e' f hmax hfix hc hAdj' hleft hBlock

private theorem card_sylow_seven_eq_eight_of_nonsolvable_odd_twenty_one_core_free
    {Q : Type*} [Group Q] [Finite Q] {u : ℕ} (hQ : Nat.card Q = 2 ^ u * 21)
    (hNS : ¬ Group.IsSolvable Q)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    Nat.card (Sylow 7 Q) = 8 := by
  by_contra hne
  have hu := binary_exponent_le_four_of_nonsolvable_odd_twenty_one_core_free hQ hNS hcore
  have hge := card_sylow_seven_ge_sixty_four_of_nonsolvable_odd_twenty_one hQ hNS hne
  obtain ⟨j, hj, hcount⟩ := exists_sylow_seven_count_pow_eight_of_odd_twenty_one hQ
  have hj' : j ≤ 1 := by omega
  have hle : Nat.card (Sylow 7 Q) ≤ 8 :=
    hcount.trans_le (Nat.pow_le_pow_right (by decide : 0 < 8) hj')
  omega

/-- A nonsolvable binary-core-free group with odd part twenty-one has
order 168 or 336. -/
theorem binary_exponent_eq_three_or_four_of_nonsolvable_odd_twenty_one_core_free
    {Q : Type*} [Group Q] [Finite Q] {u : ℕ} (hQ : Nat.card Q = 2 ^ u * 21)
    (hNS : ¬ Group.IsSolvable Q)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    u = 3 ∨ u = 4 :=
  core_exponent_eq_three_or_four_of_eight_sylow_seven hQ
    (card_sylow_seven_eq_eight_of_nonsolvable_odd_twenty_one_core_free hQ hNS hcore) hNS hcore

/-- Every nonsolvable group of odd part twenty-one falls in the previously
counted family with eight Sylow seven subgroups in its binary core quotient. -/
theorem has_eight_sylow_seven_core_quotient_of_nonsolvable_odd_twenty_one
    {E : FiniteGrp.{0}} {a : ℕ} (hE : Nat.card E = 2 ^ a * 21) (hNS : ¬ Group.IsSolvable E) :
    HasNonsolvableBinaryCoreQuotientWithEightSylowSeven E := by
  let P : Sylow 2 E := Classical.choice inferInstance
  obtain ⟨u, _, hQ, _⟩ := exists_card_sylow_core_quotient P hE (by decide)
  have hcore : ∀ N : Subgroup (E ⧸ P.normalCore), N.Normal → IsPGroup 2 N → N = ⊥ :=
    fun N hN hp => @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ P N hN hp
  have hNSQ : ¬ Group.IsSolvable (E ⧸ P.normalCore) :=
    fun h => hNS ((isSolvable_iff_sylow_core_quotient P).mpr h)
  exact ⟨P, hNSQ, card_sylow_seven_eq_eight_of_nonsolvable_odd_twenty_one_core_free hQ hNSQ hcore⟩

end Erdos1160

/-- info: 'Erdos1160.has_eight_sylow_seven_core_quotient_of_nonsolvable_odd_twenty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.has_eight_sylow_seven_core_quotient_of_nonsolvable_odd_twenty_one

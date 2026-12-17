module

public import Erdos1160.SmallOddUnitsGenerators
public import Erdos1160.SolvableOddCoreQuotient
public import Erdos1160.TernaryPlaneSylowTwo
import Mathlib.GroupTheory.Complement
import Mathlib.Tactic.IntervalCases

/-!
# Sylow two generators in the solvable odd-nine and odd-fifteen core quotients

The Sylow 2-subgroup acts faithfully by conjugation on the normal, odd Hall
subgroup. At odd part nine, this gives a faithful action on a ternary Frattini
space of dimension at most two. At odd part fifteen, it embeds in the units
modulo fifteen.
-/

@[expose] public section

namespace Erdos1160

local instance solvableOddCoreGeneratorsPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance solvableOddCoreGeneratorsPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem exists_generating_pair_transport {F F' : Type*} [Group F] [Group F']
    (e : F ≃* F') (h : ∃ g : Fin 2 → F, Subgroup.closure (Set.range g) = ⊤) :
    ∃ g : Fin 2 → F', Subgroup.closure (Set.range g) = ⊤ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨e ∘ g, ?_⟩
  rw [Set.range_comp]
  change Subgroup.closure (e.toMonoidHom '' Set.range g) = ⊤
  rw [← MonoidHom.map_closure, hg, Subgroup.map_top_of_surjective _ e.surjective]

private theorem exists_generating_pair_ternary_finrank_le_two {d : ℕ} (hd : d ≤ 2)
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod 3))) (hT : IsPGroup 2 T) :
    ∃ g : Fin 2 → T, Subgroup.closure (Set.range g) = ⊤ := by
  by_cases htwo : d = 2
  · subst d
    exact exists_generating_pair_of_ternaryPlaneGeneralLinearGroup T hT
  have hdvd : Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod 3)) ∣ 2 := by
    have hlt : d < 2 := by omega
    rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
    interval_cases d <;> decide +kernel
  let : IsCyclic T := isCyclic_of_card_dvd_prime (p := 2)
    (T.card_subgroup_dvd_card.trans hdvd)
  exact exists_generating_pair_of_cyclic_index_le_two (⊤ : Subgroup T) (by simp)

private theorem exists_generating_pair_of_order_nine_action
    {F H : Type*} [Group F] [Group H] [Finite F] [Finite H]
    (hF : IsPGroup 2 F) (hH : Nat.card H = 9) (f : F →* MulAut H)
    (hf : Function.Injective f) :
    ∃ g : Fin 2 → F, Subgroup.closure (Set.range g) = ⊤ := by
  let : Finite (MulAut H) :=
    Finite.of_injective (fun a : MulAut H => (a : H → H)) DFunLike.coe_injective
  obtain ⟨S, hS⟩ := (hF.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
  let fS : F →* S := f.codRestrict S fun x => hS ⟨x, rfl⟩
  have hfS : Function.Injective fS := fun x y h => hf (congrArg Subtype.val h)
  have hHthree : IsPGroup 3 H := IsPGroup.of_card (n := 2) hH
  obtain ⟨d, ⟨e⟩⟩ := frattini_ternary_coordinates hHthree
  have hd : d ≤ 2 := by
    have hcard : Nat.card (H ⧸ frattini H) = 3 ^ d := by
      rw [Nat.card_congr e.toEquiv]
      change Nat.card (Fin d → ZMod 3) = _
      rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    have hdiv := (frattini H).card_quotient_dvd_card
    rw [hcard, hH] at hdiv
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdiv
  obtain ⟨T, g, hg⟩ := frattini_sylow_two_gl_embedding hHthree S e
  let ψ := (T : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod 3))).subtype.comp (g.comp fS)
  have hψ : Function.Injective ψ := T.toSubgroup.subtype_injective.comp (hg.comp hfS)
  have hp := hF.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  exact exists_generating_pair_transport (MonoidHom.ofInjective hψ).symm
    (exists_generating_pair_ternary_finrank_le_two hd ψ.range hp)

private theorem exists_generating_pair_of_order_fifteen_action
    {F H : Type*} [Group F] [Group H] [Finite H] (hH : Nat.card H = 15)
    (f : F →* MulAut H) (hf : Function.Injective f) :
    ∃ g : Fin 2 → F, Subgroup.closure (Set.range g) = ⊤ := by
  let : IsCyclic H := isCyclic_of_card_fifteen hH
  let e : MulAut H ≃* (ZMod 15)ˣ :=
    cast (congrArg (fun n => MulAut H ≃* (ZMod n)ˣ) hH) (IsCyclic.mulAutMulEquiv H)
  let ψ := e.toMonoidHom.comp f
  have hψ : Function.Injective ψ := e.injective.comp hf
  exact exists_generating_pair_transport (MonoidHom.ofInjective hψ).symm
    (exists_generating_pair_subgroup_zmodUnits_fifteen ψ.range)

private theorem exists_generating_family_of_pair {F : Type*} [Group F] [Finite F] {b : ℕ}
    (hF : Nat.card F = 2 ^ b) (hpair : ∃ g : Fin 2 → F, Subgroup.closure (Set.range g) = ⊤) :
    ∃ g : Fin (min b 2) → F, Subgroup.closure (Set.range g) = ⊤ := by
  rcases b with _ | (_ | b)
  · let : Subsingleton F := (Nat.card_eq_one_iff_unique.mp hF).1
    exact ⟨Fin.elim0, Subsingleton.elim _ _⟩
  · let : IsCyclic F := isCyclic_of_prime_card (p := 2) hF
    obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic F)
    refine ⟨fun _ => x, ?_⟩
    change Subgroup.closure (Set.range (fun _ : Fin 1 => x)) = ⊤
    rw [Set.range_const, ← Subgroup.zpowers_eq_closure, hx]
  · rw [Nat.min_eq_right (show 2 ≤ b + 1 + 1 by omega)]
    exact hpair

variable {G : Type*} [Group G] [Finite G]

/-- In a solvable group with odd part nine or fifteen and trivial normal
2-core, a Sylow 2-subgroup of order `2 ^ b` has `min b 2` generators. -/
theorem exists_generators_sylow_two_of_solvable_odd_nine_or_fifteen
    [Group.IsSolvable G] (S : Sylow 2 G) {b q : ℕ} (hq : q = 9 ∨ q = 15)
    (hG : Nat.card G = 2 ^ b * q)
    (hcore : ∀ N : Subgroup G, N.Normal → IsPGroup 2 N → N = ⊥) :
    ∃ g : Fin (min b 2) → S, Subgroup.closure (Set.range g) = ⊤ := by
  obtain ⟨H, hN, hH, _, hcentral⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen hq hG hcore
  let : H.Normal := hN
  have hqodd : ¬ 2 ∣ q := by rcases hq with rfl | rfl <;> decide
  have hS := (sylow_card_index_of_card_eq_prime_pow_mul S hG hqodd).1
  have hcop : (2 ^ b).Coprime q := ((Nat.prime_two.coprime_iff_not_dvd.mpr hqodd).pow_left b)
  have hcomp : (S : Subgroup G).IsComplement' H :=
    Subgroup.isComplement'_of_coprime (by rw [hS, hH, hG]) (by rw [hS, hH]; exact hcop)
  obtain ⟨f, hf⟩ := exists_quotient_injective_mulAut_of_selfCentralizing H hcentral
  let e := hcomp.QuotientMulEquiv
  let ψ := f.comp e.symm.toMonoidHom
  have hψ : Function.Injective ψ := hf.comp e.symm.injective
  refine exists_generating_family_of_pair hS ?_
  rcases hq with rfl | rfl
  · exact exists_generating_pair_of_order_nine_action S.isPGroup' hH ψ hψ
  · exact exists_generating_pair_of_order_fifteen_action hH ψ hψ

/-- Factoring out the Sylow 2-core of a solvable group with odd part nine
or fifteen leaves a quotient whose Sylow 2-subgroup of order `2 ^ b` has
`min b 2` generators. -/
theorem exists_generators_sylow_two_of_solvable_oddCore
    [Group.IsSolvable G] (P : Sylow 2 G) (S : Sylow 2 (G ⧸ P.normalCore))
    {a q : ℕ} (hq : q = 9 ∨ q = 15) (hG : Nat.card G = 2 ^ a * q) :
    ∃ b ≤ a, Nat.card (G ⧸ P.normalCore) = 2 ^ b * q ∧
      b ≤ (if q = 9 then 4 else 3) ∧
      ∃ g : Fin (min b 2) → S, Subgroup.closure (Set.range g) = ⊤ := by
  let : Group.IsSolvable (G ⧸ P.normalCore) :=
    (isSolvable_iff_sylow_core_quotient P).mp inferInstance
  obtain ⟨b, hba, hcard, hb⟩ := exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen P hq hG
  exact ⟨b, hba, hcard, hb,
    exists_generators_sylow_two_of_solvable_odd_nine_or_fifteen S hq hcard
      (fun N hN hp => @normal_pgroup_eq_bot_sylowCore_quotient _ _ 2 _ P N hN hp)⟩

end Erdos1160

/-- info: 'Erdos1160.exists_generators_sylow_two_of_solvable_oddCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generators_sylow_two_of_solvable_oddCore

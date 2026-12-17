module

public import Erdos1160.PrimeFourthCoreModel
public import Erdos1160.PrimeFourthBlockEigenvector
public import Erdos1160.ReducibleGLThreeSylow

/-!
# Normal Sylow p-subgroups in the binary core quotient at odd part p to the fourth
-/

@[expose] public section

namespace Erdos1160

variable {p : ℕ} [Fact p.Prime]

local notation "GL₃" => Matrix.GeneralLinearGroup (Fin 3) (ZMod p)
local notation "V₃" => (Fin 3 → ZMod p)

private theorem false_of_gl_three_prime_cofactor_trivial_p_core
    (hp5 : 5 ≤ p) (H : Subgroup GL₃) {u : ℕ} (hH : Nat.card H = 2 ^ u * p)
    (hcore : ∀ N : Subgroup H, N.Normal → IsPGroup p N → N = ⊥) : False := by
  have hp2 : p ≠ 2 := by omega
  let : Group.IsSolvable H := isSolvable_of_card_two_pow_mul_prime Fact.out hp2 hH
  by_cases hred : ∃ W : Submodule (ZMod p) V₃, W ≠ ⊥ ∧ W ≠ ⊤ ∧
      ∀ g : H, W ≤ W.comap (glThreeRepresentation H g)
  · obtain ⟨W, h0, h1, hW⟩ := hred
    let S : Sylow p H := Classical.choice inferInstance
    have hS : S.normalCore = ⊥ :=
      hcore _ inferInstance (S.isPGroup'.to_le S.normalCore_le)
    exact false_of_reducible_gl_three_of_trivial_sylow_core hp5 H hH S hS W h0 h1 hW
  · apply false_of_solvable_irreducible_gl_three_of_odd_prime_cofactor p hp5 H hH hcore
    intro W h0 hW
    by_contra h1
    exact hred ⟨W, h0, h1, hW⟩

/-- The binary core quotient of a group of order `2 ^ a * p ^ 4` for
`p ≥ 5` has a normal Sylow `p` subgroup. -/
theorem exists_normal_sylow_of_prime_fourth_core_quotient {G : Type*} [Group G] [Finite G]
    {a : ℕ} (P : Sylow 2 G) (hp5 : 5 ≤ p) (hG : Nat.card G = 2 ^ a * p ^ 4) :
    ∃ S : Sylow p (G ⧸ P.normalCore), S.toSubgroup.Normal := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, _, _, S, _, hcases⟩ := prime_fourth_core_model_cases P hp5 hG
  rcases hcases with hS | ⟨_, _, hQ, hcore, f, hf⟩
  · exact ⟨S, hS⟩
  · let e := MonoidHom.ofInjective hf
    have hH : Nat.card f.range = 2 ^ u * p := (Nat.card_congr e.toEquiv).symm.trans hQ
    have hpCore (N : Subgroup f.range) (hN : N.Normal) (hpN : IsPGroup p N) : N = ⊥ :=
      (Subgroup.map_eq_bot_iff_of_injective N e.symm.injective).mp
        (hcore (N.map e.symm.toMonoidHom) (hN.map _ e.symm.surjective) (hpN.map _))
    exact (false_of_gl_three_prime_cofactor_trivial_p_core hp5 f.range hH hpCore).elim

end Erdos1160

/-- info: 'Erdos1160.exists_normal_sylow_of_prime_fourth_core_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_sylow_of_prime_fourth_core_quotient

module

public import Erdos1160.PrimeFrattini
import all Erdos1160.PrimeFrattini

/-!
# Coprime Sylow subgroups on a Frattini quotient

The kernel of the automorphism action on the Frattini quotient is a
p-group. This gives an embedding of a Sylow subgroup for any other prime
into the general linear group of the quotient.
-/

@[expose] public section

namespace Erdos1160

/-- A coprime Sylow subgroup of automorphisms embeds in a Sylow subgroup of
the general linear group on the Frattini quotient. -/
theorem frattini_sylow_gl_embedding {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {P : Type*} [Group P] [Finite P] (hpq : p ≠ q) (hP : IsPGroup p P)
    (S : Sylow q (MulAut P)) {d : ℕ}
    (e : (P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod p)) :
    ∃ T : Sylow q (Matrix.GeneralLinearGroup (Fin d) (ZMod p)),
      ∃ f : S →* T, Function.Injective f := by
  let V := Fin d → ZMod p
  let g := (Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ZMod p)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V)
  let v := g.symm.toMonoidHom.comp
    ((primeMulAutToLinearEquiv p d).comp (MulAut.congr e).toMonoidHom)
  have hv : Function.Injective v := g.symm.injective.comp
    ((primeMulAutToLinearEquiv_injective p d).comp (MulAut.congr e).injective)
  let φ := frattiniQuotientMulAut P
  have hφ : Function.Injective (φ.domRestrict S.toSubgroup) := by
    rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot]
    exact IsPGroup.disjoint_of_ne p q hpq _ _
      (isPGroup_ker_frattiniQuotientMulAut P hP) S.isPGroup'
  let l := v.comp φ
  obtain ⟨T, hT⟩ := (S.isPGroup'.map l).exists_le_sylow
  let f : S →* T := (l.domRestrict S.toSubgroup).codRestrict T
    (fun x => hT (Subgroup.mem_map_of_mem l x.property))
  refine ⟨T, f, fun a b h => hφ (hv ?_)⟩
  exact congrArg (fun x : T => (x : Matrix.GeneralLinearGroup (Fin d) (ZMod p))) h

/-- The linear group orders in dimensions at most `a` bound the coprime
Sylow subgroup order for a group of order `p ^ a`. -/
theorem card_sylow_mulAut_le_of_prime_power {p q a B : ℕ} [Fact p.Prime] [Fact q.Prime]
    {P : Type*} [Group P] [Finite P] (hpq : p ≠ q) (hP : Nat.card P = p ^ a)
    (S : Sylow q (MulAut P)) (hB : ∀ d ≤ a,
      q ^ (Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p))).factorization q ≤ B) :
    Nat.card S ≤ B := by
  have hgroup : IsPGroup p P := IsPGroup.of_card hP
  obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates hgroup
  have hdiv := prime_frattini_dimension_dvd_card e
  rw [hP] at hdiv
  have hd : d ≤ a := (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hdiv
  obtain ⟨T, f, hf⟩ := frattini_sylow_gl_embedding hpq hgroup S e
  have hT := hB d hd
  rw [← T.card_eq_multiplicity] at hT
  exact (Nat.card_le_card_of_injective f hf).trans hT

/--
info: 'Erdos1160.frattini_sylow_gl_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frattini_sylow_gl_embedding

/--
info: 'Erdos1160.card_sylow_mulAut_le_of_prime_power' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_sylow_mulAut_le_of_prime_power

end Erdos1160

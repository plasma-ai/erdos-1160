module

public import Erdos1160.SolvableNormalAbelian
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A normal elementary abelian subgroup of a solvable group

The elements killed by a prime power map in a normal abelian subgroup
form a normal elementary abelian subgroup. Cauchy's theorem supplies a
nontrivial element when the prime divides the order of the subgroup.
-/

@[expose] public section

namespace Erdos1160

private theorem finite_commGroup_mulEquiv_elementary {H : Type*} [CommGroup H] [Finite H]
    [Nontrivial H] (p : ℕ) [Fact p.Prime] (hp : ∀ h : H, h ^ p = 1) :
    ∃ r : ℕ, 0 < r ∧ Nonempty (H ≃* Multiplicative (Fin r → ZMod p)) := by
  let : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule fun h => by
    apply Additive.toMul.injective
    exact hp h.toMul
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod p) (Additive H)
  let b := Module.Basis.ofVectorSpace (ZMod p) (Additive H)
  let : Nonempty ι := b.index_nonempty
  let c := b.reindex (Finite.equivFin ι)
  exact ⟨_, Nat.card_pos, ⟨AddEquiv.toMultiplicativeRight c.equivFun.toAddEquiv⟩⟩

/-- A nontrivial finite solvable group has a nontrivial normal elementary abelian subgroup. -/
theorem exists_normal_elementary_abelian {G : Type*} [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] :
    ∃ (N : Subgroup G) (p r : ℕ), N.Normal ∧ p.Prime ∧ 0 < r ∧
      Nonempty (N ≃* Multiplicative (Fin r → ZMod p)) := by
  classical
  obtain ⟨A, hA, hne, hcomm⟩ := exists_nontrivial_normal_abelian (G := G)
  let : IsMulCommutative A := hcomm
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := IsMulCommutative.is_comm.comm }
  have hcard : 1 < Nat.card A := (Subgroup.one_lt_card_iff_ne_bot A).mpr hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard.ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := A) p hpdvd
  let T := (powMonoidHom p : A →* A).ker
  let N := T.map A.subtype
  have huT : u ∈ T := by
    change u ^ p = 1
    rw [← hu, pow_orderOf_eq_one]
  have hu_ne : u ≠ 1 := by
    intro heq
    rw [heq, orderOf_one] at hu
    exact hp.ne_one hu.symm
  let : Nontrivial T := ⟨⟨⟨u, huT⟩, 1, fun h => hu_ne (congrArg Subtype.val h)⟩⟩
  have hmem (x : G) : x ∈ N ↔ x ∈ A ∧ x ^ p = 1 := by
    constructor
    · rintro ⟨v, hv, rfl⟩
      change v ^ p = 1 at hv
      exact ⟨v.property, congrArg Subtype.val hv⟩
    · rintro ⟨hxA, hxpow⟩
      exact ⟨⟨x, hxA⟩, Subtype.ext hxpow, rfl⟩
  have hN : N.Normal := ⟨fun x hx g => by
    obtain ⟨hxA, hxpow⟩ := (hmem x).mp hx
    refine (hmem _).mpr ⟨hA.conj_mem x hxA g, ?_⟩
    rw [← MulAut.conj_apply, ← map_pow, hxpow, map_one]⟩
  have hpow (t : T) : t ^ p = 1 := Subtype.ext t.property
  obtain ⟨r, hr, ⟨e⟩⟩ := finite_commGroup_mulEquiv_elementary p hpow
  let f := T.equivMapOfInjective A.subtype A.subtype_injective
  exact ⟨N, p, r, hN, hp, hr, ⟨f.symm.trans e⟩⟩

end Erdos1160

/-- info: 'Erdos1160.exists_normal_elementary_abelian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_elementary_abelian

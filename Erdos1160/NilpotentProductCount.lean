module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.Nilpotent

/-!
# Counting finite nilpotent groups by their Sylow factors
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

private noncomputable def nilpotentSylow (G : Type) [Group G] [Finite G] {b : ℕ}
    (p : b.primeFactors) : Sylow p G :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  default

private noncomputable def nilpotentMulEquivSylowPi (G : Type) [Group G] [Finite G]
    [Group.IsNilpotent G] {b : ℕ} (hG : Nat.card G = b) :
    (∀ p : b.primeFactors, (nilpotentSylow G p : Subgroup G)) ≃* G := by
  subst b
  letI (p : (Nat.card G).primeFactors) : Fact (Nat.Prime (p : ℕ)) :=
    ⟨Nat.prime_of_mem_primeFactors p.property⟩
  letI (p : (Nat.card G).primeFactors) : Unique (Sylow p G) :=
    Sylow.unique_of_normal (nilpotentSylow G p) inferInstance
  exact (MulEquiv.piCongrRight (fun p => (MulEquiv.piUnique
    (fun P : Sylow p G => (P : Subgroup G))).symm)).trans
    (Sylow.directProductOfNormal fun _ => inferInstance)

/-- A nilpotent group class is determined by the isomorphism classes of its Sylow factors. -/
theorem gWith_nilpotent_le_sylow_product (b : ℕ) :
    gWith (fun G => Group.IsNilpotent G) b ≤
      ∏ p ∈ b.primeFactors, g (p ^ b.factorization p) := by
  classical
  let I := b.primeFactors
  let X := classesWith (fun G => Group.IsNilpotent G) b
  let Y (p : I) := cls '' {G : FiniteGrp.{0} | Nat.card G = p ^ b.factorization p}
  have hrep (x : X) : ∃ G : FiniteGrp.{0}, Nat.card G = b ∧ Group.IsNilpotent G ∧ cls G = x.val := by
    obtain ⟨G, ⟨hG, hnil⟩, hcls⟩ := x.property
    exact ⟨G, hG, hnil, hcls⟩
  choose G hG hnil hcls using hrep
  let P (x : X) (p : I) := FiniteGrp.of ((nilpotentSylow (G x) p : Sylow p (G x)) : Subgroup (G x))
  have hP (x : X) (p : I) : Nat.card (P x p) = p ^ b.factorization p := by
    let : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    exact (nilpotentSylow (G x) p).card_eq_multiplicity.trans
      (congrArg (fun t : ℕ => (p : ℕ) ^ t.factorization p) (hG x))
  let encode (x : X) : ∀ p : I, Y p := fun p => ⟨cls (P x p), P x p, hP x p, rfl⟩
  have hinj : Function.Injective encode := by
    intro x y hxy
    have he (p : I) : cls (P x p) = cls (P y p) :=
      congrArg (fun z : ∀ p : I, Y p => (z p).val) hxy
    let e (p : I) := Classical.choice ((cls_eq_iff _ _).mp (he p))
    let : Group.IsNilpotent (G x) := hnil x
    let : Group.IsNilpotent (G y) := hnil y
    let f := (nilpotentMulEquivSylowPi (G x : Type) (hG x)).symm.trans
      ((MulEquiv.piCongrRight e).trans (nilpotentMulEquivSylowPi (G y : Type) (hG y)))
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr ⟨f⟩).trans (hcls y)))
  let (p : I) : Finite (Y p) := classes_finite _
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (∀ p : I, Y p) := Nat.card_le_card_of_injective encode hinj
    _ = ∏ p : I, Nat.card (Y p) := Nat.card_pi
    _ = _ := Finset.prod_coe_sort I (fun p => g (p ^ b.factorization p))

/-- An odd prime-power class bound multiplies over the primary components
of each finite nilpotent group of odd order. -/
theorem gWith_nilpotent_le_of_odd_prime_power_bound (b : ℕ) (hb : Odd b)
    (hprime : ∀ p e : ℕ, p.Prime → p ≠ 2 → g (p ^ e) ≤ p ^ (e + 1).choose 3) :
    gWith (fun G => Group.IsNilpotent G) b ≤
      ∏ p ∈ b.primeFactors, p ^ (b.factorization p + 1).choose 3 := by
  apply (gWith_nilpotent_le_sylow_product b).trans
  apply Finset.prod_le_prod
  intro p hp
  exact hprime p (b.factorization p) (Nat.prime_of_mem_primeFactors hp)
    (fun he => hb.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp))

end Erdos1160

/-- info: 'Erdos1160.gWith_nilpotent_le_sylow_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nilpotent_le_sylow_product

/-- info: 'Erdos1160.gWith_nilpotent_le_of_odd_prime_power_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nilpotent_le_of_odd_prime_power_bound

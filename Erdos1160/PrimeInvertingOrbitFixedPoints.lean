module

public import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Fintype.BigOperators

/-!
# Fixed points for a map that inverts an odd-order action
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- A map inverting an odd-order action fixes at most one point in each orbit. -/
theorem card_fixedPoints_le_orbitQuotient_of_inverts {P X : Type*} [Group P] [Finite P]
    [Finite X] [MulAction P X] (hP : Odd (Nat.card P)) (f : X → X)
    (hinv : ∀ (g : P) (x : X), f (g • x) = g⁻¹ • f x) :
    Nat.card (Function.fixedPoints f) ≤ Nat.card (orbitRel.Quotient P X) := by
  let code (x : Function.fixedPoints f) : orbitRel.Quotient P X := Quotient.mk'' (x : X)
  apply Nat.card_le_card_of_injective code
  intro x y h
  have horbit : (x : X) ∈ orbit P (y : X) := orbitRel_apply.mp (Quotient.exact' h)
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp horbit
  have hfx : f (x : X) = x := x.property
  have hfy : f (y : X) = y := y.property
  have hginv : g⁻¹ • (y : X) = x := by
    simpa only [hg, hfx, hfy] using (hinv g (y : X)).symm
  have hsq : (g ^ 2) • (y : X) = y := by
    calc
      (g ^ 2) • (y : X) = g • (g⁻¹ • (y : X)) := by rw [pow_two, mul_smul, hg, hginv]
      _ = y := smul_inv_smul _ _
  have hgen : g ∈ Subgroup.zpowers (g ^ 2) := mem_zpowers_pow_iff.mpr
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun hd => hP.not_two_dvd_nat (hd.trans (orderOf_dvd_natCard g))))
  exact Subtype.ext (hg.symm.trans (smul_eq_self_of_mem_zpowers hgen hsq))

/-- The nonsingleton orbits of a prime-order action all have the prime size. -/
theorem card_eq_one_add_prime_mul_orbitQuotient_sub_one {P X : Type*} [Group P] [Finite P]
    [Finite X] [MulAction P X] {p : ℕ} (hp : p.Prime) (hP : Nat.card P = p)
    (hfix : Nat.card (fixedPoints P X) = 1) :
    Nat.card X = 1 + p * (Nat.card (orbitRel.Quotient P X) - 1) := by
  classical
  let Ω := orbitRel.Quotient P X
  let : Fintype Ω := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  let (o : Ω) : Fintype (orbit P o.out) := Fintype.ofFinite _
  obtain ⟨x₀, hx₀⟩ := Nat.card_eq_one_iff_exists.mp hfix
  let o₀ : Ω := Quotient.mk'' (x₀ : X)
  let size (o : Ω) := Nat.card (orbit P o.out)
  have hsingle (o : Ω) : size o = 1 ↔ o = o₀ := by
    rw [show size o = Nat.card (orbit P o.out) from rfl, Nat.card_eq_fintype_card,
      ← mem_fixedPoints_iff_card_orbit_eq_one]
    constructor
    · intro ho
      have h := congrArg Subtype.val (hx₀ ⟨o.out, ho⟩)
      exact (Quotient.out_eq' o).symm.trans (congrArg Quotient.mk'' h)
    · rintro rfl
      have hm : o₀.out ∈ orbit P (x₀ : X) := Quotient.exact'
        (show (Quotient.mk'' o₀.out : Ω) = Quotient.mk'' (x₀ : X) from Quotient.out_eq' o₀)
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp hm
      rw [← hg, (mem_fixedPoints.mp x₀.property) g]
      exact x₀.property
  have hsize (o : Ω) (ho : o ≠ o₀) : size o = p := by
    have hd : size o ∣ p := by
      rw [show size o = Nat.card (orbit P o.out) from rfl,
        Nat.card_congr (orbitEquivQuotientStabilizer P o.out), ← hP]
      exact Subgroup.card_quotient_dvd_card _
    exact ((Nat.dvd_prime hp).mp hd).resolve_left (fun hs => ho ((hsingle o).mp hs))
  have hsum : Nat.card X = ∑ o : Ω, size o := by
    rw [Nat.card_congr (selfEquivSigmaOrbits P X), Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun o _ => (Nat.card_eq_fintype_card (α := orbit P o.out)).symm)
  have htail : ∑ o ∈ Finset.univ.erase o₀, size o = p * (Fintype.card Ω - 1) := by
    calc
      ∑ o ∈ Finset.univ.erase o₀, size o = ∑ _o ∈ Finset.univ.erase o₀, p :=
        Finset.sum_congr rfl (fun o ho => hsize o (Finset.mem_erase.mp ho).1)
      _ = p * (Fintype.card Ω - 1) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ o₀), Nat.mul_comm]
  rw [hsum, ← Finset.sum_erase_add Finset.univ size (Finset.mem_univ o₀), htail,
    (hsingle o₀).mpr rfl, Nat.card_eq_fintype_card (α := Ω)]
  exact Nat.add_comm _ _

end Erdos1160

/-- info: 'Erdos1160.card_fixedPoints_le_orbitQuotient_of_inverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_fixedPoints_le_orbitQuotient_of_inverts

/-- info: 'Erdos1160.card_eq_one_add_prime_mul_orbitQuotient_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_eq_one_add_prime_mul_orbitQuotient_sub_one

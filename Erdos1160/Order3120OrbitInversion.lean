module

public import Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1040SylowFixedPoints
import Erdos1160.PrimeInvertingOrbitFixedPoints

/-!
# Involutions fixing a point in every orbit of a Sylow thirteen subgroup
-/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160

/-- When the number of fixed points meets the odd-order orbit bound, the
inverter preserves every orbit. -/
private theorem forall_orbit_of_full_inverting_fixed_count {A X : Type*} [Group A] [Finite A]
    [Finite X] [MulAction A X] (hA : Odd (Nat.card A)) (f : X → X)
    (hi : ∀ (a : A) (x : X), f (a • x) = a⁻¹ • f x)
    (hc : Nat.card (Function.fixedPoints f) = Nat.card (orbitRel.Quotient A X)) :
    ∀ x, (Quotient.mk'' (f x) : orbitRel.Quotient A X) = Quotient.mk'' x := by
  let code (x : Function.fixedPoints f) : orbitRel.Quotient A X := Quotient.mk'' (x : X)
  have hinj : Function.Injective code := by
    intro x y h
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact' h))
    have hfx : f (x : X) = x := x.property
    have hfy : f (y : X) = y := y.property
    have hginv : g⁻¹ • (y : X) = x := by simpa only [hg, hfx, hfy] using (hi g (y : X)).symm
    have hsq : (g ^ 2) • (y : X) = y := by
      calc
        _ = g • (g⁻¹ • (y : X)) := by rw [pow_two, mul_smul, hg, hginv]
        _ = y := smul_inv_smul _ _
    have hgen : g ∈ zpowers (g ^ 2) := mem_zpowers_pow_iff.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr
      fun hd => hA.not_two_dvd_nat (hd.trans (orderOf_dvd_natCard g)))
    exact Subtype.ext (hg.symm.trans (smul_eq_self_of_mem_zpowers hgen hsq))
  intro x
  obtain ⟨y, hy⟩ := ((Nat.bijective_iff_injective_and_card code).mpr ⟨hinj, hc⟩).surjective (Quotient.mk'' x)
  obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact' hy.symm))
  rw [← ha, hi, y.property]
  exact (Quotient.sound' (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨a⁻¹, rfl⟩))).trans
    (Quotient.sound' (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨a, rfl⟩))).symm

/-- A point stabilizer involution with four fixed Sylow subgroups cannot also
invert a commuting element of order three. -/
theorem order3120_no_simultaneous_inversion {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 13)] (P : Sylow 13 G) (hp : Nat.card P = 13)
    (hc : Nat.card (Sylow 13 G) = 40) {t y : G}
    (ht : InvertsSubgroup t P.toSubgroup) (ht2 : t ^ 2 = 1)
    (htc : Nat.card (fixedBy (Sylow 13 G) t) = 4)
    (hy : orderOf y = 3) (hyc : y ∈ centralizer (P : Set G)) (hinv : t * y * t⁻¹ = y⁻¹) : False := by
  let X := Sylow 13 G
  let Ω := orbitRel.Quotient P.toSubgroup X
  let code (x : X) : Ω := Quotient.mk'' x
  let : Nonempty Ω := ⟨code P⟩
  have hsz := card_eq_one_add_prime_mul_orbitQuotient_sub_one (Fact.out : Nat.Prime 13) hp
    (card_fixedPoints_sylow_self P)
  change Nat.card X = 1 + 13 * (Nat.card Ω - 1) at hsz
  have hcX : Nat.card X = 40 := hc
  have hΩ : Nat.card Ω = 4 := by omega
  have htcode (x : X) : code (t • x) = code x :=
    forall_orbit_of_full_inverting_fixed_count (A := P.toSubgroup) (hp.symm ▸ (by decide : Odd 13))
      (t • ·) (fun a x => by
        change t • ((a : G) • x) = (a : G)⁻¹ • (t • x)
        rw [← mul_smul, ← mul_smul, mul_inv_eq_iff_eq_mul.mp (ht a a.property)])
      (htc.trans hΩ.symm) x
  have hrespect {x z : X} (h : code x = code z) : code (y • x) = code (y • z) := by
    obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact' h))
    apply Quotient.sound'
    apply orbitRel_apply.mpr
    refine mem_orbit_iff.mpr ⟨a, ?_⟩
    change (a : G) • (y • z) = y • x
    rw [← ha]
    change (a : G) • (y • z) = y • ((a : G) • z)
    rw [← mul_smul, ← mul_smul, mem_centralizer_iff.mp hyc a a.property]
  have htself : t⁻¹ = t := (eq_inv_of_mul_eq_one_left (by simpa [pow_two] using ht2)).symm
  have hpair (x : X) : code (y⁻¹ • x) = code (y • x) := by
    rw [← hinv, htself, mul_smul, mul_smul, htcode]
    exact hrespect (htcode x)
  have hy3 : y ^ 3 = 1 := hy ▸ pow_orderOf_eq_one y
  have hsquare (x : X) : code (y • (y • x)) = code x := by
    simpa only [inv_smul_smul] using (hpair (y • x)).symm
  have hsame (x : X) : code (y • x) = code x := by
    have hthree : y • (y • (y • x)) = x := by
      calc
        _ = (y ^ 3) • x := by simp [pow_succ, mul_smul]
        _ = x := by rw [hy3, one_smul]
    exact (hsquare (y • x)).symm.trans (congrArg code hthree)
  have hfix (x : X) : y • x = x := by
    obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact' (hsame x)))
    have hcomm : Commute (a : G) y := mem_centralizer_iff.mp hyc a a.property
    have hstab : (a : G)⁻¹ * y ∈ stabilizer G x := by
      change ((a : G)⁻¹ * y) • x = x
      rw [mul_smul, ← ha]
      exact inv_smul_smul _ _
    have ha13 : (a : G) ^ 13 = 1 := by
      have ha' := pow_card_eq_one' (x := a)
      rw [hp] at ha'
      exact congrArg Subtype.val ha'
    have hy13 : y ^ 13 = y := by rw [show 13 = 3 * 4 + 1 by decide, pow_add, pow_mul, hy3, one_pow, one_mul, pow_one]
    have heq : ((a : G)⁻¹ * y) ^ 13 = y := by rw [hcomm.inv_left.mul_pow, inv_pow, ha13, inv_one, one_mul, hy13]
    exact heq ▸ (stabilizer G x).pow_mem hstab 13
  have hne : y ≠ 1 := fun h => (by decide : 3 ≠ 1) (hy.symm.trans (h ▸ orderOf_one))
  have hlt := order1040_simple_fixedBy_sylow_lt (p := 13) hne (by rw [hc]; decide)
  have hall : fixedBy X y = Set.univ := Set.eq_univ_of_forall (fun x => mem_fixedBy.mpr (hfix x))
  change Nat.card (fixedBy X y) < Nat.card X at hlt
  rw [hall, Nat.card_coe_set_eq, Set.ncard_univ] at hlt
  exact (Nat.lt_irrefl _) hlt

end Erdos1160

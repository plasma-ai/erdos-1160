module

public import Erdos1160.Order3648ProperDivisors
public import Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.EvenInvolutionFixedPoints
import Erdos1160.PrimeInvertingOrbitFixedPoints
import Erdos1160.SimpleAbelianSylowTransfer

/-!
# Fixed points of a Sylow nineteen inverter at order 3648
-/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

private theorem simple_fixedBy_mod_four {G X : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    [Finite X] [MulAction G X] (hg : 2 < Nat.card G) {t : G} (ht : t ^ 2 = 1) :
    Nat.card (fixedBy X t) ≡ Nat.card X [MOD 4] := by
  classical
  let : Fintype X := Fintype.ofFinite _
  let f := MulAction.toPermHom G X
  have hsq : f t ^ 2 = 1 := by rw [← map_pow, ht, map_one]
  have hm := card_fixedPoints_modEq_four_of_sign_eq_one (f t) hsq
    (sign_eq_one_of_simple_of_two_lt_card hg f t)
  change Nat.card (Function.fixedPoints (f t)) ≡ Nat.card X [MOD 4]
  simpa only [Nat.card_eq_fintype_card] using hm

/-- On an action with no fixed point of a prime-order subgroup, its inverter fixes
at most one point for each full orbit. -/
theorem card_fixedBy_mul_prime_le_of_inverts {G X : Type*} [Group G] [Finite G]
    [Finite X] [MulAction G X] {p : ℕ} [Fact p.Prime] (P : Subgroup G) (hP : Nat.card P = p)
    (hp : Odd p) (hfree : ∀ x : X, x ∉ fixedPoints P X) {t : G} (hi : InvertsSubgroup t P) :
    Nat.card (fixedBy X t) * p ≤ Nat.card X := by
  classical
  let Ω := orbitRel.Quotient P X
  let : Fintype Ω := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  let (o : Ω) : Fintype (orbit P o.out) := Fintype.ofFinite _
  have hsize (o : Ω) : Nat.card (orbit P o.out) = p := by
    have hd : Nat.card (orbit P o.out) ∣ p := by
      rw [Nat.card_congr (orbitEquivQuotientStabilizer P o.out), ← hP]
      exact Subgroup.card_quotient_dvd_card _
    refine ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left ?_
    intro he
    exact hfree o.out (mem_fixedPoints_iff_card_orbit_eq_one.mpr
      ((Nat.card_eq_fintype_card (α := orbit P o.out)).symm.trans he))
  have hcard : Nat.card X = Nat.card Ω * p := by
    rw [Nat.card_congr (selfEquivSigmaOrbits P X), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [← Nat.card_eq_fintype_card, hsize, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hinv (a : P) (x : X) : t • (a • x) = a⁻¹ • (t • x) := by
    change t • ((a : G) • x) = ((a : G)⁻¹) • (t • x)
    rw [← mul_smul, ← mul_smul, mul_inv_eq_iff_eq_mul.mp (hi a a.property)]
  have hle : Nat.card (fixedBy X t) ≤ Nat.card Ω :=
    card_fixedPoints_le_orbitQuotient_of_inverts (hP.symm ▸ hp) (t • ·) hinv
  exact (Nat.mul_le_mul_right p hle).trans_eq hcard.symm

/-- A Sylow nineteen normalizer in a nonsolvable group of order 3648 contains
an inverter fixing precisely four Sylow nineteen subgroups. -/
theorem order3648_exists_reflection (G : FiniteGrp.{0}) (hG : Nat.card G = 3648)
    (hn : ¬ Group.IsSolvable G) [Fact (Nat.Prime 19)] (P : Sylow 19 G) :
    ∃ t : G, orderOf t = 2 ∧ InvertsSubgroup t (P : Subgroup G) ∧
      t ∈ normalizer (P : Set G) ∧ Nat.card (fixedBy (Sylow 19 G) t) = 4 := by
  classical
  let : IsSimpleGroup G := isSimpleGroup_of_order3648_nonsolvable G hG hn
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hP, hd, hN⟩ := order3648_sylow_nineteen G hG hn P
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsMulCommutative P := (inferInstance : IsCyclic P).isMulCommutative
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (P : Set G)) 2
    (hN.symm ▸ (by decide : 2 ∣ 38))
  let t : G := x
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe x).trans hx
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hproper : (P : Subgroup G) ≠ ⊤ := by
    intro he
    change Nat.card (P : Subgroup G) = _ at hP
    rw [he, card_top, hG] at hP
    contradiction
  have hnot : t ∉ P := fun hm => (by decide : ¬ 2 ∣ 19)
    (ht ▸ hP ▸ (P : Subgroup G).orderOf_dvd_natCard hm)
  have hi : InvertsSubgroup t (P : Subgroup G) := fun y hy =>
    sylow_abelian_normalizer_involution_inverts P hproper (by rw [hN, hP]) x.property hnot
      (by simpa only [pow_two] using hsq) hy
  have hle := card_fixedBy_sylow_le_of_inverts P hP (by decide) hi
  have h4 := simple_fixedBy_mod_four (X := Sylow 19 G)
    (G := G) (by rw [hG]; decide) hsq
  have hmem : P ∈ fixedBy (Sylow 19 G) t := mem_fixedBy.mpr
    (Sylow.smul_eq_iff_mem_normalizer.mpr x.property)
  let : Nonempty (fixedBy (Sylow 19 G) t) := ⟨⟨P, hmem⟩⟩
  have hpos := Nat.card_pos (α := fixedBy (Sylow 19 G) t)
  change _ % 4 = _ % 4 at h4
  rw [hd] at hle h4
  exact ⟨t, ht, hi, x.property, by omega⟩

end Erdos1160

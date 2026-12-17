module

public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.NormNum

/-!
# Seven-subgroups of automorphisms of a group of order sixteen

A nontrivial seven-group of automorphisms has exactly two common fixed points.
The action on a nontrivial orbit of size seven is therefore faithful, since
its kernel would fix all seven elements of that orbit.
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- The automorphism group of a group of order sixteen has at most one
factor of seven in its order. -/
theorem forty_nine_not_dvd_card_mulAut_order_sixteen {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 16) : ¬ 49 ∣ Nat.card (MulAut P) := by
  classical
  intro h49
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Finite (MulAut P) := Finite.of_injective (fun e : MulAut P => (e : P → P))
    DFunLike.coe_injective
  obtain ⟨A, hA⟩ := Sylow.exists_subgroup_card_pow_prime 7 (n := 2) h49
  have hAp : IsPGroup 7 A := IsPGroup.of_card hA
  let : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by rw [hA]; decide)
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨x, hx⟩ : ∃ x : P, a • x ≠ x := by
    by_contra! h
    exact ha (FaithfulSMul.eq_of_smul_eq_smul fun x => (h x).trans (one_smul A x).symm)
  let O := orbit A x
  let : Fintype O := Fintype.ofFinite O
  have hOlarge : Nat.card O ≤ 16 :=
    hP ▸ Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  obtain ⟨d, hd⟩ := hAp.card_orbit x
  have hpowle : 7 ^ d ≤ 16 := hd ▸ hOlarge
  have hd1 : d ≤ 1 := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 7) (show 2 ≤ d by omega)
    omega
  have hd0 : d ≠ 0 := by
    intro he
    have hcard : Fintype.card (orbit A x) = 1 := by
      rw [Fintype.card_eq_nat_card, hd, he, pow_zero]
    exact hx ((mem_fixedPoints_iff_card_orbit_eq_one.mpr hcard) a)
  have hO : Nat.card O = 7 := by rw [hd, show d = 1 by omega, pow_one]
  let f := toPermHom A O
  have hker : f.ker ≠ ⊥ := by
    intro hk
    have hdiv := Subgroup.card_dvd_of_injective f (f.ker_eq_bot_iff.mp hk)
    rw [hA, Nat.card_perm, hO] at hdiv
    exact (by decide : ¬ 7 ^ 2 ∣ Nat.factorial 7) hdiv
  let : Nontrivial f.ker := (Subgroup.nontrivial_iff_ne_bot f.ker).mpr hker
  obtain ⟨b, hb⟩ := exists_ne (1 : f.ker)
  have hproper : fixedPoints f.ker P ≠ Set.univ := by
    intro h
    apply hb
    apply FaithfulSMul.eq_of_smul_eq_smul (α := P)
    intro y
    have hy : y ∈ fixedPoints f.ker P := h ▸ Set.mem_univ y
    exact (hy b).trans (one_smul _ _).symm
  have hlt : Nat.card (fixedPoints f.ker P) < 16 := by
    rw [Nat.card_coe_set_eq, ← hP]
    exact Set.ncard_lt_card hproper
  have hmod := (hAp.to_subgroup f.ker).card_modEq_card_fixedPoints P
  have hdiv : Nat.card (fixedPoints f.ker P) ∣ 16 :=
    hP ▸ (FixedPoints.subgroup f.ker P).card_subgroup_dvd_card
  have hcases : Nat.card (fixedPoints f.ker P) = 2 ∨
      Nat.card (fixedPoints f.ker P) = 9 := by
    rw [hP] at hmod
    change 16 % 7 = Nat.card (fixedPoints f.ker P) % 7 at hmod
    omega
  have hfixed := hcases.resolve_right fun h => (by decide : ¬ 9 ∣ 16) (h ▸ hdiv)
  have hsub : O ⊆ fixedPoints f.ker P := by
    intro y hy q
    have hq := congrArg (fun e : Equiv.Perm O => e ⟨y, hy⟩) (MonoidHom.mem_ker.mp q.property)
    exact congrArg Subtype.val hq
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hO, hfixed] at hle
  omega

/-- info: 'Erdos1160.forty_nine_not_dvd_card_mulAut_order_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forty_nine_not_dvd_card_mulAut_order_sixteen

end Erdos1160

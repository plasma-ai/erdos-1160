module

public import Erdos1160.FrattiniAutomorphism
public import Mathlib.GroupTheory.Sylow

/-!
# Conjugacy in the Frattini action

When the subgroup order is coprime to the kernel order, two subgroups of
prime order are conjugate exactly when their images are conjugate in the image group.
-/

@[expose] public section

open scoped Pointwise
open MulAction

namespace Erdos1160

variable {G H : Type*} [Group G] [Group H]

private theorem map_conjugate (f : G →* H) (X : Subgroup G) (a : G) :
    (X.map (MulAut.conj a).toMonoidHom).map f =
      (X.map f).map (MulAut.conj (f a)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

private theorem exists_sylow_of_card_prime {q : ℕ} [Fact q.Prime] [Finite G]
    (X : Subgroup G) (hX : Nat.card X = q) (hG : ¬ q ^ 2 ∣ Nat.card G) :
    ∃ P : Sylow q G, P.toSubgroup = X := by
  have hXp : IsPGroup q X := IsPGroup.of_card (n := 1) (by simpa using hX)
  obtain ⟨P, hP⟩ := hXp.exists_le_sylow
  obtain ⟨d, hd⟩ := P.isPGroup'.exists_card_eq
  have hd1 : d ≤ 1 := by
    by_contra! hd2
    have hdiv := P.toSubgroup.card_subgroup_dvd_card
    rw [hd] at hdiv
    exact hG ((pow_dvd_pow q (by omega : 2 ≤ d)).trans hdiv)
  have hcard : Nat.card P ≤ q := by
    rw [hd]
    simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out (p := q.Prime)).pos hd1
  exact ⟨P, (Subgroup.eq_of_le_of_card_ge hP (hX ▸ hcard)).symm⟩

/-- Two subgroups of the same prime order with equal images are conjugate
when that prime does not divide the order of the kernel. -/
theorem conjugate_prime_subgroups_of_map_eq {q : ℕ} [Fact q.Prime] [Finite G]
    (f : G →* H) (hker : ¬ q ∣ Nat.card f.ker) (X Y : Subgroup G)
    (hX : Nat.card X = q) (hY : Nat.card Y = q) (hmap : X.map f = Y.map f) :
    ∃ a : G, X.map (MulAut.conj a).toMonoidHom = Y := by
  let B := (X.map f).comap f
  have hXB : X ≤ B := X.le_comap_map f
  have hYB : Y ≤ B := by
    change Y ≤ (X.map f).comap f
    rw [hmap]
    exact Y.le_comap_map f
  have hKB : f.ker ≤ B := f.ker_le_comap (X.map f)
  have hcardXmap : Nat.card (X.map f) ∣ q := by
    have hd := Subgroup.card_range_dvd (f.comp X.subtype)
    rwa [MonoidHom.range_comp, X.range_subtype, hX] at hd
  have hBmap : B.map f = X.map f := Subgroup.map_comap_eq_self (X.map_le_range f)
  have hBcard := (f.ker.subgroupOf B).card_mul_index
  have hKcard := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKB).toEquiv
  have hindex : (f.ker.subgroupOf B).index = Nat.card (B.map f) :=
    Subgroup.relIndex_ker B f
  rw [hKcard, hindex, hBmap] at hBcard
  have hq : q.Prime := Fact.out
  have hB : ¬ q ^ 2 ∣ Nat.card B := by
    rw [← hBcard]
    obtain hd | hd := (Nat.dvd_prime hq).mp hcardXmap
    · rw [hd, mul_one]
      exact fun h => hker ((dvd_pow_self q (by decide : 2 ≠ 0)).trans h)
    · rw [hd, pow_two]
      exact fun h => hker (Nat.dvd_of_mul_dvd_mul_right hq.pos h)
  have hX' := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hXB).toEquiv).trans hX
  have hY' := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hYB).toEquiv).trans hY
  obtain ⟨P, hP⟩ := exists_sylow_of_card_prime _ hX' hB
  obtain ⟨Q, hQ⟩ := exists_sylow_of_card_prime _ hY' hB
  obtain ⟨a, ha⟩ := exists_smul_eq B P Q
  have hPQ := congrArg (fun R : Sylow q B => R.toSubgroup) ha
  rw [Sylow.coe_subgroup_smul, hP, hQ, Subgroup.pointwise_smul_def] at hPQ
  change (X.subgroupOf B).map (MulAut.conj a).toMonoidHom = Y.subgroupOf B at hPQ
  have hconj := congrArg (fun R : Subgroup B => R.map B.subtype) hPQ
  rw [map_conjugate, Subgroup.map_subgroupOf_eq_of_le hXB, Subgroup.map_subgroupOf_eq_of_le hYB] at hconj
  exact ⟨a.val, hconj⟩

/-- When the subgroup order is coprime to the kernel order, conjugacy of
prime-order subgroups is equivalent to conjugacy in the image group. -/
theorem conjugate_prime_subgroups_iff_map {q : ℕ} [Fact q.Prime] [Finite G]
    (f : G →* H) (hker : ¬ q ∣ Nat.card f.ker) (X Y : Subgroup G)
    (hX : Nat.card X = q) (hY : Nat.card Y = q) :
    (∃ a : G, X.map (MulAut.conj a).toMonoidHom = Y) ↔
      ∃ b : f.range, (X.map f).map (MulAut.conj b.val).toMonoidHom = Y.map f := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨f a, a, rfl⟩, (map_conjugate f X a).symm⟩
  · rintro ⟨⟨b, a, rfl⟩, hb⟩
    have hX' : Nat.card (X.map (MulAut.conj a).toMonoidHom) = q := by
      rw [Subgroup.card_map_of_injective (MulAut.conj a).injective, hX]
    rw [← map_conjugate] at hb
    obtain ⟨c, hc⟩ := conjugate_prime_subgroups_of_map_eq f hker _ Y hX' hY hb
    have hcomp : (MulAut.conj c).toMonoidHom.comp (MulAut.conj a).toMonoidHom =
        (MulAut.conj (c * a)).toMonoidHom := by
      rw [map_mul]
      rfl
    exact ⟨c * a, by rwa [Subgroup.map_map, hcomp] at hc⟩

/-- Prime-order automorphism subgroups at a different prime are conjugate
exactly when their Frattini images are conjugate in the Frattini image group. -/
theorem conjugate_prime_mulAut_subgroups_iff_frattini {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P) (hpq : q ≠ p)
    (X Y : Subgroup (MulAut P)) (hX : Nat.card X = q) (hY : Nat.card Y = q) :
    (∃ a : MulAut P, X.map (MulAut.conj a).toMonoidHom = Y) ↔
      ∃ b : (frattiniQuotientMulAut P).range,
        (X.map (frattiniQuotientMulAut P)).map (MulAut.conj b.val).toMonoidHom =
          Y.map (frattiniQuotientMulAut P) := by
  let : Finite (MulAut P) := Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  have hker : ¬ q ∣ Nat.card (frattiniQuotientMulAut P).ker := by
    obtain ⟨n, hn⟩ := (isPGroup_ker_frattiniQuotientMulAut P hP).exists_card_eq
    exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
      ((Fact.out (p := q.Prime)).dvd_of_dvd_pow (hn ▸ h)))
  exact conjugate_prime_subgroups_iff_map (frattiniQuotientMulAut P) hker X Y hX hY

end Erdos1160

/-- info: 'Erdos1160.conjugate_prime_mulAut_subgroups_iff_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.conjugate_prime_mulAut_subgroups_iff_frattini

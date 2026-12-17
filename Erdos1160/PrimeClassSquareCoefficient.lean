module

public import Erdos1160.CharacterClassMultiplication
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem inverse_of_class_involution {G : Type*} [Group G] (t : G) (ht : orderOf t = 2)
    {y : G} (hy : y ∈ (ConjClasses.mk t).carrier) : y⁻¹ = y := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (ConjClasses.mem_carrier_iff_mk_eq.mp hy)).symm
  have ho : orderOf y = 2 := by rw [← hg]; exact ((MulAut.conj g).orderOf_eq t).trans ht
  have h2 : y * y = 1 := by rw [← pow_two, ← ho, pow_orderOf_eq_one]
  exact (eq_inv_of_mul_eq_one_left h2).symm

private theorem conjugate_reverser {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) (x u : G) (hx : orderOf x = p) (hu : MulAut.conj u x = x⁻¹)
    (c : G) (hc : c ∈ zpowers x) : IsConj u (c * u) := by
  have hpow (y : G) (hy : y ∈ zpowers x) : MulAut.conj u y = y⁻¹ := by
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hy
    rw [map_zpow, hu, inv_zpow]
  let j := (p + 1) / 2
  have hodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨l, hl⟩ := hodd
  have hj : j + j = p + 1 := by dsimp [j]; omega
  have hcp : c ^ p = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    have := (zpowers x).orderOf_dvd_natCard hc
    rwa [Nat.card_zpowers, hx] at this
  have hh := hpow ((c ^ j)⁻¹) ((zpowers x).inv_mem ((zpowers x).pow_mem hc j))
  have hmove : u * (c ^ j)⁻¹ = c ^ j * u := by
    simpa only [inv_inv] using mul_inv_eq_iff_eq_mul.mp hh
  refine isConj_iff.mpr ⟨c ^ j, ?_⟩
  rw [mul_assoc, hmove, ← mul_assoc, ← pow_add, hj, pow_succ, hcp, one_mul]

theorem classMulCoeff_square_eq_zero_or_prime {G : Type*} [Group G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x t : G) (hx : orderOf x = p) (ht : orderOf t = 2)
    (hC : centralizer ({x} : Set G) = zpowers x) :
    let k := MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk x)
    k = 0 ∨ k = p := by
  classical
  let S := (ConjClasses.mk t).carrier
  let F := {q : G × G // q.1 ∈ S ∧ q.2 ∈ S ∧ q.1 * q.2 = x}
  change _ = 0 ∨ _ = p
  rw [MonoidAlgebra.classMulCoeff_eq (z := x) ConjClasses.mem_carrier_mk]
  change Nat.card F = 0 ∨ Nat.card F = p
  by_cases he : Nat.card F = 0
  · exact Or.inl he
  right
  obtain ⟨q⟩ := (Nat.card_ne_zero.mp he).1
  have hrev (r : F) : MulAut.conj r.val.1 x = x⁻¹ ∧ MulAut.conj r.val.2 x = x⁻¹ := by
    obtain ⟨⟨u, v⟩, hu, hv, heq⟩ := r
    change u * v = x at heq
    have hi := inverse_of_class_involution t ht hu
    have hj := inverse_of_class_involution t ht hv
    have hu2 : u * u = 1 := by simpa only [hi] using inv_mul_cancel u
    have hv2 : v * v = 1 := by simpa only [hj] using inv_mul_cancel v
    change u * x * u⁻¹ = x⁻¹ ∧ v * x * v⁻¹ = x⁻¹
    rw [← heq, mul_inv_rev, hi, hj]
    constructor
    · rw [← mul_assoc u u, hu2, one_mul]
    · calc
        v * (u * v) * v = (v * u) * (v * v) := by group
        _ = v * u := by rw [hv2, mul_one]
  let C := centralizer ({x} : Set G)
  have hcard : Nat.card C = p := by change Nat.card (centralizer _) = p; rw [hC, Nat.card_zpowers,hx]
  have hinto (r : F) : r.val.1 * q.val.1 ∈ C := by
    apply mem_centralizer_singleton_iff.mpr
    apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj (r.val.1 * q.val.1) x = x
    rw [map_mul, MulAut.mul_apply, (hrev q).1, map_inv, (hrev r).1, inv_inv]
  let f (r : F) : C := ⟨_, hinto r⟩
  have hf : Function.Injective f := by
    intro a b heq
    have ha : a.val.1 = b.val.1 := mul_right_cancel (congrArg Subtype.val heq)
    apply Subtype.ext
    apply Prod.ext ha
    apply mul_left_cancel (a := a.val.1)
    rw [a.property.2.2, ha, b.property.2.2]
  have hmem (u : G) (hu : u ∈ S) (hi : MulAut.conj u x = x⁻¹) (c : C) : c.val * u ∈ S := by
    have hc := c.property
    change c.val ∈ centralizer ({x} : Set G) at hc
    rw [hC] at hc
    have h := conjugate_reverser hp x u hx hi c.val hc
    exact ConjClasses.mem_carrier_iff_mk_eq.mpr ((ConjClasses.mk_eq_mk_iff_isConj.mpr h.symm).trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp hu))
  have hprod (c : C) : (c.val * q.val.1) * (c.val * q.val.2) = x := by
    have hc := c.property
    change c.val ∈ centralizer ({x} : Set G) at hc
    rw [hC] at hc
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp hc
    have hu : MulAut.conj q.val.1 c.val = c.val⁻¹ := by rw [← hi, map_zpow, (hrev q).1, inv_zpow]
    have hm := mul_inv_eq_iff_eq_mul.mp hu
    calc
      _ = c.val * (q.val.1 * c.val) * q.val.2 := by group
      _ = _ := by rw [hm, ← mul_assoc, mul_inv_cancel, one_mul, q.property.2.2]
  let g (c : C) : F := ⟨(c.val * q.val.1, c.val * q.val.2),
    hmem _ q.property.1 (hrev q).1 c, hmem _ q.property.2.1 (hrev q).2 c, hprod c⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext
    (mul_right_cancel (congrArg (fun r : F => r.val.1) h))
  exact le_antisymm (hcard ▸ Nat.card_le_card_of_injective f hf)
    (hcard ▸ Nat.card_le_card_of_injective g hg)

theorem classMulCoeff_square_eq_prime_of_inverts {G : Type*} [Group G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x t : G) (hx : orderOf x = p) (ht : orderOf t = 2)
    (hinv : t * x * t⁻¹ = x⁻¹) (hC : centralizer ({x} : Set G) = zpowers x) :
    MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk x) = p := by
  refine (classMulCoeff_square_eq_zero_or_prime hp x t hx ht hC).resolve_left ?_
  rw [MonoidAlgebra.classMulCoeff_eq (z := x) ConjClasses.mem_carrier_mk]
  apply Nat.card_ne_zero.mpr
  refine ⟨⟨⟨(x * t, t), ?_, ConjClasses.mem_carrier_mk, ?_⟩⟩, inferInstance⟩
  · exact ConjClasses.mem_carrier_iff_mk_eq.mpr (ConjClasses.mk_eq_mk_iff_isConj.mpr
      (conjugate_reverser hp x t hx hinv x (mem_zpowers x)).symm)
  · change x * t * t = x
    rw [mul_assoc, ← pow_two, ← ht, pow_orderOf_eq_one, mul_one]

end Erdos1160

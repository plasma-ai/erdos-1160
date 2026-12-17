module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

open scoped IsMulCommutative

namespace Erdos1160

private theorem aut_eq_id_or_inv_of_prime_card {A : Type*} [Group A] [Finite A]
    {p : ℕ} [Fact p.Prime] (hA : Nat.card A = p) (e : MulAut A) (he : e ^ 2 = 1) :
    e = 1 ∨ ∀ x : A, e x = x⁻¹ := by
  classical
  by_cases h : e = 1
  · exact Or.inl h
  right
  let F := e.toMonoidHom.eqLocus (MonoidHom.id A)
  have hF : Nat.card F ∣ p := hA ▸ F.card_subgroup_dvd_card
  have hbot : F = ⊥ := by
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hF with hF | hF
    · exact (F.eq_bot_iff_card).mpr hF
    · have htop := (F.card_eq_iff_eq_top).mp (hF.trans hA.symm)
      exfalso
      apply h
      ext x
      have hx : x ∈ F := by rw [htop]; trivial
      exact hx
  let : IsCyclic A := isCyclic_of_prime_card hA
  intro x
  have hxx : e (e x) = x := by
    have hx := DFunLike.congr_fun he x
    simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using hx
  have hx : x * e x ∈ F := by
    change e (x * e x) = x * e x
    rw [map_mul, hxx, mul_comm]
  have hx1 : x * e x = 1 := by rwa [hbot, Subgroup.mem_bot] at hx
  calc
    e x = x⁻¹ * (x * e x) := by simp
    _ = x⁻¹ := by rw [hx1, mul_one]

/-- For prime odd part congruent to three modulo four, the action of the
normalizer of the odd Sylow subgroup is trivial or inversion. -/
theorem prime_sylow_normalizer_action_eq_one_or_inv {G : Type*} [Group G] [Finite G]
    {p a : ℕ} [Fact p.Prime] (hG : Nat.card G = 2 ^ a * p) (hp4 : p % 4 = 3)
    (P : Sylow p G) (x : Subgroup.normalizer ((P : Subgroup G) : Set G)) :
    (P : Subgroup G).normalizerMonoidHom x = 1 ∨
      ∀ y : P, (P : Subgroup G).normalizerMonoidHom x y = y⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hP := (sylow_card_index_of_card_eq_two_pow_mul_prime P hp2 hG).1
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : Finite (MulAut P) :=
    Finite.of_injective (fun f : MulAut P => (f : P → P)) DFunLike.coe_injective
  let e := (P : Subgroup G).normalizerMonoidHom x
  have hA : Nat.card (MulAut P) = p - 1 := by
    rw [IsCyclic.card_mulAut, hP, Nat.totient_prime hp]
  have hd : orderOf e ∣ p - 1 := hA ▸ orderOf_dvd_natCard e
  have hGd : orderOf e ∣ 2 ^ a * p := hG ▸
    ((orderOf_map_dvd (P : Subgroup G).normalizerMonoidHom x).trans
      ((orderOf_dvd_natCard x).trans (Subgroup.card_subgroup_dvd_card _)))
  have hcp : p.Coprime (p - 1) := (Nat.coprime_self_sub_right hp.one_lt.le).mpr (by simp)
  have hpow : orderOf e ∣ 2 ^ a :=
    (Nat.Coprime.coprime_dvd_right hd hcp).symm.dvd_of_dvd_mul_right hGd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hpow
  have hk2 : k ≤ 1 := by
    by_contra! h
    have h₄ : 4 ∣ p - 1 := (show 4 ∣ 2 ^ k by
      rw [show (4 : ℕ) = 2 ^ 2 by decide]
      exact pow_dvd_pow _ (by omega)).trans (hk ▸ hd)
    obtain ⟨d, h₄⟩ := h₄
    omega
  have he : e ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hk ▸
    (show 2 ^ k ∣ 2 from (pow_dvd_pow 2 hk2).trans (by simp)))
  exact aut_eq_id_or_inv_of_prime_card hP e he

end Erdos1160

module

public import Erdos1160.PrimeOrderPermutationImages
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Data.Fintype.BigOperators

public section
open Subgroup

namespace Erdos1160

theorem prime_subgroups_mul_pred_le (G : Type*) [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    Nat.card {H : Subgroup G // Nat.card H = p} * (p - 1) ≤ Nat.card {g : G // orderOf g = p} := by
  classical
  let S := {H : Subgroup G // Nat.card H = p}
  let : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let := Fintype.ofFinite S
  let F (H : S) := {x : H.val // x ≠ 1}
  have hrec (H : S) (v : F H) : zpowers (v.val : G) = H.val := by
    have hle : zpowers (v.val : G) ≤ H.val := zpowers_le.mpr v.val.property
    have hd := H.property ▸ card_dvd_of_le hle
    have hne : (v.val : G) ≠ 1 := fun he => v.property (Subtype.ext he)
    have hcard := ((Nat.dvd_prime hp).mp hd).resolve_left (fun hh =>
      hne (mem_bot.mp ((Subgroup.card_eq_one.mp hh) ▸ (mem_zpowers (v.val : G)))))
    exact eq_of_le_of_card_ge hle (H.property.trans hcard.symm).le
  let f (z : Σ H : S, F H) : {g : G // orderOf g = p} :=
    ⟨z.2.val, by rw [← Nat.card_zpowers, hrec z.1 z.2, z.1.property]⟩
  have hi : Function.Injective f := by
    rintro ⟨H,u⟩ ⟨K,v⟩ he
    have hv := congrArg (fun w : {g : G // orderOf g = p} => w.val) he
    change (u.val : G) = (v.val : G) at hv
    have heq := Subtype.ext ((hrec H u).symm.trans ((congrArg zpowers hv).trans (hrec K v)))
    change H = K at heq
    subst K
    exact congrArg (Sigma.mk H) (Subtype.ext (Subtype.ext hv))
  have hc (H : S) : Nat.card (F H) = p - 1 := by
    have h := Nat.card_congr (Equiv.optionSubtypeNe (1 : H.val))
    rw [Finite.card_option, H.property] at h
    change Nat.card (F H) + 1 = p at h
    omega
  have hh := Nat.card_le_card_of_injective f hi
  rwa [Nat.card_sigma, funext hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at hh

theorem card_five_subgroups_of_order_twenty_five_le (A : Type*) [Group A] [Finite A]
    (hA : Nat.card A = 25) : Nat.card {H : Subgroup A // Nat.card H = 5} ≤ 6 := by
  have h := (prime_subgroups_mul_pred_le A Nat.prime_five).trans
    (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun g : A => orderOf g = 5)))
  rw [hA] at h
  omega

theorem card_order_thirteen_subgroups_perm_twenty_six_le :
    Nat.card {H : Subgroup (Equiv.Perm (Fin 26)) // Nat.card H = 13} ≤
      primeOrderPermutationCount 26 13 / 12 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
  exact (prime_subgroups_mul_pred_le _ (by decide : Nat.Prime 13)).trans
    (card_prime_order_permutations_le 26 (by decide))

end Erdos1160

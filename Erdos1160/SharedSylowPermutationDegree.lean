module

public import Erdos1160.SharedSylowPrimeIndex
public import Erdos1160.SylowMarkedTwoGenerators
public import Erdos1160.SeedThirteenPrimeSocleDivisors

@[expose] public section

open Finset Equiv Subgroup

namespace Erdos1160.SeedThirteen

theorem exists_faithful_action_of_shared_sylow_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p a m n u v d : ℕ} (hp : p.Prime) (hG : Nat.card G = n)
    (hn : n = p ^ a * m) (hm : ¬ p ∣ m) (hu : p ^ a = u) (hv : 1 < v)
    (hvu : v * p = u) (hmin : u.minFac = p) (hlt : u < n)
    (hc : ∀ c ∈ m.divisors, c ≡ 1 [MOD p] → c = 1 ∨ ¬ p ^ 2 ∣ c - 1)
    (ht : ∀ d ∈ u.divisors, d < u → d ≠ v → p ^ 2 ∣ u / d)
    (hdegree : ∀ i ∈ socleFactoredDivisors m, 1 < i → (u * (p + 1)) * i ≤ n →
      (i ≤ 32 → n ∣ i.factorial) → (∃ b ∈ socleFactoredDivisors (m / i), 1 < b ∧ b ≡ 1 [MOD p]) → i = d) :
    ∃ f : G →* Perm (Fin d), Function.Injective f := by
  obtain ⟨H, hH, hf, hsmall, b, c, hb, hmod, hdiv, he⟩ :=
    exists_small_index_and_sylow_count_of_shared_sylow_test hp hG hn hm hu hv hvu hmin hlt hc ht
  have hpos : 0 < u := hu ▸ pow_pos hp.pos _
  rw [Nat.mul_assoc, hn, hu] at he
  have hprod := Nat.eq_of_mul_eq_mul_left hpos he
  have hmpos : 0 < m := by
    by_contra! he
    have hm0 : m = 0 := by omega
    exact hm (hm0 ▸ dvd_zero p)
  have hi := hdegree H.index (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
    ⟨hprod ▸ dvd_mul_left _ _, hmpos.ne'⟩) (one_lt_index_of_ne_top hH) hsmall (fun _ => hf) (by
      refine ⟨b, ?_, hb, hmod⟩
      rw [socleFactoredDivisors_eq, ← hprod, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
      exact Nat.mem_divisors.mpr ⟨hdiv, fun he => hmpos.ne' (by simp [← hprod, he])⟩)
  exact exists_embedding_of_simple_subgroup_index H hH hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exists_faithful_action_of_simple_order5600 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 5600) : ∃ f : G →* Perm (Fin 14), Function.Injective f :=
  exists_faithful_action_of_shared_sylow_index (p := 5) (a := 2) (m := 224) (u := 25) (v := 5)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exists_faithful_action_of_simple_order5880 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 5880) : ∃ f : G →* Perm (Fin 15), Function.Injective f :=
  exists_faithful_action_of_shared_sylow_index (p := 7) (a := 2) (m := 120) (u := 49) (v := 7)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exists_faithful_action_of_simple_order7056 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 7056) : ∃ f : G →* Perm (Fin 18), Function.Injective f :=
  exists_faithful_action_of_shared_sylow_index (p := 7) (a := 2) (m := 144) (u := 49) (v := 7)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedThirteen

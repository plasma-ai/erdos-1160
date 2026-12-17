module

public import Erdos1160.NormalPrime
public import Erdos1160.SylowCore

/-!
# Prime-order Sylow subgroups at a coprime cofactor

The divisors of the cofactor satisfying Sylow's congruence determine when
the normal prime-order extension count applies.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- A unique divisor satisfying Sylow's congruence forces the Sylow subgroup
of order `p` to be normal. -/
theorem exists_normal_prime_of_unique_sylow_count {G : Type*} [Group G] [Finite G]
    {p m : ℕ} (hp : p.Prime) (hcop : p.Coprime m)
    (hcount : ∀ d : ℕ, d ∣ m → d ≡ 1 [MOD p] → d = 1)
    (hG : Nat.card G = p * m) : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.choice inferInstance
  have hP : Nat.card P = p ∧ P.index = m := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (by simpa only [pow_one] using hG) (hp.coprime_iff_not_dvd.mp hcop)
  have hs := hcount (Nat.card (Sylow p G)) (hP.2 ▸ P.card_dvd_index)
    (card_sylow_modEq_one p G)
  let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hs.le
  exact ⟨P, P.normal_of_subsingleton, hP.1⟩

/-- When the Sylow count must equal one, there are at most `m` classes per
class of groups of order `m`. -/
theorem g_prime_mul_le_of_unique_sylow_count {p m : ℕ} (hp : p.Prime) (hcop : p.Coprime m)
    (hcount : ∀ d : ℕ, d ∣ m → d ≡ 1 [MOD p] → d = 1) : g (p * m) ≤ m * g m := by
  let : Fact p.Prime := ⟨hp⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = p * m} =
      {G : FiniteGrp.{0} | Nat.card G = p * m ∧ HasNormalPrime p G} := by
    ext G
    exact ⟨fun h => ⟨h, exists_normal_prime_of_unique_sylow_count hp hcop hcount h⟩, And.left⟩
  calc
    g (p * m) = gWith (HasNormalPrime p) (p * m) := by
      unfold g gWith
      rw [horders]
    _ ≤ m * g m := normal_prime_classes_le p m hcop

/-- At order forty, the Sylow five subgroup is normal. -/
theorem g_forty_le : g 40 ≤ 8 * g 8 := by
  apply g_prime_mul_le_of_unique_sylow_count Nat.prime_five (by decide : Nat.Coprime 5 8)
  intro d hd hm
  have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
  change d % 5 = 1 % 5 at hm
  have h : d = 1 ∨ d = 6 := by omega
  rcases h with rfl | rfl
  · rfl
  · exact ((by decide : ¬ 6 ∣ 8) hd).elim

end Erdos1160

/-- info: 'Erdos1160.g_forty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_forty_le

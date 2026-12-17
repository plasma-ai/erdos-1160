module

public import Erdos1160.SylowCore
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.Subgroup.Simple

/-! # Fixed elements in an abelian Sylow three subgroup at order 4032 -/

@[expose] public section

open Subgroup

namespace Erdos1160

open scoped IsMulCommutative in
/-- A point of the abelian Sylow fixed by its whole normalizer is trivial. -/
theorem order4032_eq_one_of_normalizer_fixed {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 3)] (hG : Nat.card G = 4032) (P : Sylow 3 G)
    (x : P) (hfix : ∀ n ∈ normalizer (P : Set G), Commute n (x : G)) : x = 1 := by
  classical
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 448) hG (by decide)
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hP
  let F := MonoidHom.transfer (MonoidHom.id P)
  have htop : F.ker = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal F.ker).resolve_left (fun he => by
    have hd := Subgroup.card_dvd_of_injective F (F.ker_eq_bot_iff.mp he)
    rw [hG, hP] at hd
    exact (by decide : ¬ 4032 ∣ 9) hd)
  have hker : F (x : G) = 1 := MonoidHom.mem_ker.mp (htop.symm ▸ mem_top (x : G))
  have hkey (k : ℕ) (g : G) (h : g⁻¹ * (x : G) ^ k * g ∈ P) :
      g⁻¹ * (x : G) ^ k * g = (x : G) ^ k := by
    obtain ⟨n, hn, he⟩ := P.conj_eq_normalizer_conj_of_mem _ g (P.pow_mem x.property k) h
    exact he.trans ((hfix n hn).pow_right k).inv_mul_cancel
  have hpow := MonoidHom.transfer_eq_pow (MonoidHom.id P) (x : G) hkey
  change F (x : G) = _ at hpow
  rw [hker] at hpow
  have hxpow : x ^ P.index = 1 := Subtype.ext (congrArg Subtype.val hpow.symm)
  have hd := orderOf_dvd_of_pow_eq_one hxpow
  have hp : Nat.card (↥P) = 9 := hP
  have hc := (orderOf_dvd_natCard x).trans hp.dvd
  rw [hi] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hd hc))

end Erdos1160

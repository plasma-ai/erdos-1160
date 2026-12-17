module

public import Erdos1160.MaximalPrimeSylowCentralizer
public import Erdos1160.Order16320SylowSeventeen
import Erdos1160.Order1680SimpleNormalizers

/-!
# Exclusion of a simple group of order 16320
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- The Sylow seventeen subgroup is self-centralizing, forcing the excluded
two-orbit character restriction. -/
theorem not_isSimpleGroup_of_order16320 (G : FiniteGrp.{0}) (hG : Nat.card G = 16320) :
    ¬ IsSimpleGroup G := by
  intro hs
  let : IsSimpleGroup G := hs
  have hn : ¬ Group.IsSolvable G := by
    intro hsol
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hsol)
    have hprime : Nat.Prime (Nat.card G) := IsSimpleGroup.prime_card
    rw [hG] at hprime
    have hdiv := (Nat.dvd_prime hprime).mp (by decide : 2 ∣ 16320)
    omega
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let P : Sylow 17 G := default
  obtain ⟨hP, hS, hN⟩ := order16320_sylow_seventeen G hG hn P
  have hodd := not_two_dvd_sylow_centralizer_of_inversion_bound (by decide : Odd 17) P hP
    (by rw [hG]; decide)
    (order16320_le_normalizer_of_proper G hG P hP) (by
      rw [hS]
      intro n h17 h4
      change n % 17 = 1 at h17
      change n % 4 = 0 at h4
      omega)
  let f := P.toSubgroup.normalizerMonoidHom
  obtain ⟨hprod, hd, _⟩ := order1680_prime_sylow_centralizer_arithmetic hn P hP
  change Nat.card (centralizer (P : Set G)) * Nat.card f.range = _ at hprod
  rw [hN] at hprod
  change Nat.card f.range ∣ 16 at hd
  have hdiv : Nat.card f.range ∣ 136 := hprod ▸ dvd_mul_left _ _
  have htab : ∀ d ∈ (136 : ℕ).divisors, d ∣ 16 → ¬ 2 ∣ 136 / d → 136 / d = 17 := by
    decide +kernel
  have hquot : 136 / Nat.card f.range = Nat.card (centralizer (P : Set G)) := by
    rw [← hprod, Nat.mul_div_cancel _ Nat.card_pos]
  exact false_of_order16320_self_centralizing G hG hn P (hquot ▸
    htab _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) hd (hquot ▸ hodd))

theorem gWith_order16320_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 16320 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 16320 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hs⟩
    exact not_isSimpleGroup_of_order16320 G hG hs
  simp [gWith, he]

end Erdos1160

/-- info: 'Erdos1160.gWith_order16320_simple_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order16320_simple_eq_zero

module

public import Erdos1160.Order4320TenCentralizer
public import Erdos1160.FullPrimeNormalizerFusion
public import Erdos1160.PrimeClassSquareCoefficient
public import Erdos1160.Order1680SimpleNormalizers
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup

namespace Erdos1160.Order4320

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exists_full_five_involution {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 4320) (hns : ¬ Group.IsSolvable G) :
    ∃ x t : G, orderOf x = 5 ∧ orderOf t = 2 ∧
      (∀ a : ZMod 5, a ≠ 0 → IsConj x (x ^ a.val)) ∧
      Nat.card (centralizer ({x} : Set G)) = 5 ∧
      MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk x) = 5 ∧
      4 ∣ Nat.card (centralizer ({t} : Set G)) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have h := actual_incidence_conditions 3 (by decide : 2 < 4320) hG
    (by decide : 4320 = 5 * 864) (by decide) hns P
  have track : ∀ r ∈ (864 : ℕ).divisors, primeSylowIncidenceConditions 3 4320 5 r →
      r = 36 ∨ r = 216 := by decide +kernel
  have hn := (track _ h.2.2.1 h.2.2.2).resolve_left (false_of_simple_order4320_thirty_six_fives hG)
  have hP : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 864) hG (by decide)).1
  have hN : Nat.card (normalizer (P : Set G)) = 20 := by
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer,hn,hG] at h
    omega
  obtain ⟨hprod, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  rw [hN] at hprod
  let r := Nat.card P.toSubgroup.normalizerMonoidHom.range
  change r ∣ 4 at hd
  change 1 < r at hlt
  change Nat.card (centralizer (P : Set G)) * r = 20 at hprod
  have hr : r = 2 ∨ r = 4 :=
    (show ∀ r ∈ (4 : ℕ).divisors, 1 < r → r = 2 ∨ r = 4 by decide) r (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hlt
  have hC : Nat.card (centralizer (P : Set G)) = 5 := by
    rcases hr with he | he <;> rw [he] at hprod
    · exact (false_of_simple_order4320_five_centralizer_ten hG hn P (by omega)).elim
    · omega
  obtain ⟨x,t,hx,_,hc,hf,ht,hi,hd⟩ := exists_generator_involution_of_full_prime_normalizer
    (p := 5) (by decide) P.toSubgroup hP hN hC
  refine ⟨x,t,hx,ht,hf,?_,classMulCoeff_square_eq_prime_of_inverts (by decide) x t hx ht hi hc,hd⟩
  rw [hc,Nat.card_zpowers,hx]

end Erdos1160.Order4320

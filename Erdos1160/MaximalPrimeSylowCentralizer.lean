module

public import Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.EvenInvolutionFixedPoints

/-!
# Involutions in centralizers of maximal prime Sylow normalizers
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

/-- Suppose every proper overgroup of a prime-order Sylow subgroup P normalizes P.
An involution centralizing P cannot fix more Sylows than an inverting involution:
it would then centralize every Sylow it fixes, and P would be the only one. -/
theorem not_two_dvd_sylow_centralizer_of_inversion_bound {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (P : Sylow p G) (hP : Nat.card P = p) (hG : 2 < Nat.card G)
    (hmax : ∀ C : Subgroup G, C ≠ ⊤ → P.toSubgroup ≤ C → C ≤ normalizer (P : Set G))
    (hbound : ∀ n : ℕ, n ≡ 1 [MOD p] → n ≡ Nat.card (Sylow p G) [MOD 4] →
      1 + (Nat.card (Sylow p G) - 1) / p < n) :
    ¬ 2 ∣ Nat.card (centralizer (P : Set G)) := by
  classical
  intro hd
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (P : Set G)) 2 hd
  let t : G := z
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe z).trans hz
  let C := centralizer ({t} : Set G)
  have hPC : P.toSubgroup ≤ C := fun x hx => mem_centralizer_singleton_iff.mpr
    (mem_centralizer_iff.mp z.property x hx)
  have hCt : C ≠ ⊤ := by
    intro he
    have hcenter : t ∈ center G := mem_center_iff.mpr fun g => by
      apply mem_centralizer_singleton_iff.mp
      change g ∈ C
      rw [he]
      exact mem_top g
    let K := zpowers t
    let : K.Normal := normal_of_le_center (zpowers_le.mpr hcenter)
    have hK : Nat.card K = 2 := (Nat.card_zpowers t).trans ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with h | h
    · rw [h, card_bot] at hK; omega
    · rw [h, card_top] at hK; omega
  let X := Sylow p G
  let : Fintype X := Fintype.ofFinite X
  let a := MulAction.toPermHom G X
  have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hs : (a t) ^ 2 = 1 := by rw [← map_pow, ht2, map_one]
  have hsign := sign_eq_one_of_simple_of_two_lt_card hG a t
  have h4 : Nat.card (fixedBy X t) ≡ Nat.card X [MOD 4] := by
    change Nat.card (Function.fixedPoints (a t)) ≡ Nat.card X [MOD 4]
    simpa only [Nat.card_eq_fintype_card] using card_fixedPoints_modEq_four_of_sign_eq_one (a t) hs hsign
  have hf := hbound _ (card_fixedBy_sylow_modEq_one_of_centralizes P hP z.property) h4
  have hone (Q : fixedBy X t) : Q.val = P := by
    have hQN : t ∈ normalizer (Q.val : Set G) := Sylow.smul_eq_iff_mem_normalizer.mp Q.property
    have hQ : Nat.card Q.val = p := (Nat.card_congr (Q.val.equiv P).toEquiv).trans hP
    rcases involution_centralizes_or_inverts_prime_subgroup Q.val.toSubgroup hQ ht2 hQN with hc | hi
    · have hQC : Q.val.toSubgroup ≤ C := fun x hx => mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp hc x hx)
      have hfix : P ∈ fixedPoints Q.val.toSubgroup X :=
        fun g => Sylow.smul_eq_iff_mem_normalizer.mpr (hmax C hCt hPC (hQC g.property))
      exact Sylow.ext (Q.val.is_maximal' P.isPGroup' (Q.val.isPGroup'.sylow_mem_fixedPoints_iff.mp hfix)).symm
    · exact (hf.not_ge (card_fixedBy_sylow_le_of_inverts Q.val hQ hp hi)).elim
  have hle : Nat.card (fixedBy X t) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr ⟨fun x y => Subtype.ext ((hone x).trans (hone y).symm)⟩
  change 1 + (Nat.card X - 1) / p < Nat.card (fixedBy X t) at hf
  exact (not_lt_of_ge hle) ((Nat.le_add_right 1 _).trans_lt hf)

end Erdos1160

/-- info: 'Erdos1160.not_two_dvd_sylow_centralizer_of_inversion_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.not_two_dvd_sylow_centralizer_of_inversion_bound

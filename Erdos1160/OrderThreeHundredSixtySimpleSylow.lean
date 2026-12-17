module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.GroupTheory.Transfer
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Sylow three subgroups of simple groups of order 360

Simplicity excludes all proper subgroup indices below six. Transfer excludes
forty Sylow three subgroups, so the action on the Sylow three subgroups has
ten points.
-/

@[expose] public section

open scoped IsMulCommutative

namespace Erdos1160

/-- A proper subgroup of a simple group of order 360 has index at least six. -/
theorem order_three_hundred_sixty_simple_index_ge_six {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 360) (H : Subgroup G) (hH : H ≠ ⊤) : 6 ≤ H.index := by
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right fun h =>
    hH (top_le_iff.mp (h ▸ H.normalCore_le))
  have hd := card_core_quotient_dvd_factorial H
  rw [hcore, ← Subgroup.index_eq_card, Subgroup.index_bot, hG] at hd
  by_contra! h
  exact (by decide : ¬ 360 ∣ Nat.factorial 5) (hd.trans (Nat.factorial_dvd_factorial (by omega)))

/-- A Sylow three subgroup of a group of order 360 has order nine. -/
theorem order_three_hundred_sixty_sylow_three_card {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 360) (P : Sylow 3 G) : Nat.card P = 9 :=
  (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 40) hG (by decide)).1

/-- A simple group of order 360 has exactly ten Sylow three subgroups. -/
theorem order_three_hundred_sixty_simple_card_sylow_three {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 360) : Nat.card (Sylow 3 G) = 10 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 40) hG (by decide)
  have hP' : Nat.card P = 9 := hP
  let N := Subgroup.normalizer (P : Set G)
  have hN : N ≠ ⊤ := by
    intro h
    let : (P : Subgroup G).Normal := Subgroup.normalizer_eq_top_iff.mp h
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) with hbot | htop
    · have he := (Subgroup.eq_bot_iff_card _).mp hbot
      omega
    · rw [htop, Subgroup.card_top, hG] at hP'
      contradiction
  have hlow : 6 ≤ Nat.card (Sylow 3 G) := P.card_eq_index_normalizer ▸
    order_three_hundred_sixty_simple_index_ge_six hG N hN
  have hd : Nat.card (Sylow 3 G) ∣ 40 := hi ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 3 G
  change Nat.card (Sylow 3 G) % 3 = 1 at hm
  have hcases : ∀ n : Fin 41, 6 ≤ n.val → n.val ∣ 40 → n.val % 3 = 1 → n.val = 10 ∨ n.val = 40 := by
    decide +kernel
  rcases hcases ⟨Nat.card (Sylow 3 G), Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hlow hd hm
    with h | h
  · exact h
  · change Nat.card (Sylow 3 G) = 40 at h
    have hcardN : Nat.card N = 9 := by
      have he := N.card_mul_index
      rw [← P.card_eq_index_normalizer, h, hG] at he
      omega
    have hNP : N = P :=
      (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (hcardN.trans hP'.symm).le).symm
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hP
    have hc : N ≤ Subgroup.centralizer (P : Set G) := hNP.symm ▸ P.le_centralizer
    let K := (MonoidHom.transferSylow P hc).ker
    have hK : Nat.card K = 40 :=
      (MonoidHom.ker_transferSylow_isComplement' P hc).index_eq_card.symm.trans hi
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hbot | htop
    · have he := (Subgroup.eq_bot_iff_card _).mp hbot
      omega
    · rw [htop, Subgroup.card_top, hG] at hK
      contradiction

/-- If the Sylow three subgroups intersect trivially, the chosen Sylow three
subgroup acts regularly on the other nine. -/
theorem exists_sylow_three_regular_label_of_order_three_hundred_sixty {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 360) (h3 : Nat.card (Sylow 3 G) = 10)
    (hti : ∀ {P Q : Sylow 3 G} {x : G}, x ≠ 1 → x ∈ (P : Subgroup G) → x ∈ (Q : Subgroup G) → P = Q)
    (P : Sylow 3 G) : ∃ e : Option P ≃ Sylow 3 G, e none = P ∧
      ∀ (a : P) (x : Option P), (a : G) • e x = e (x.map (a * ·)) := by
  classical
  obtain ⟨Q, hQP⟩ : ∃ Q : Sylow 3 G, Q ≠ P := by
    by_contra! he
    let : Subsingleton (Sylow 3 G) := ⟨fun Q R => (he Q).trans (he R).symm⟩
    have hle := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 3 G))
    omega
  have hfix (a : P) : (a : G) • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer a.2)
  let f (a : P) : {R : Sylow 3 G // R ≠ P} := ⟨(a : G) • Q, by
    intro he
    have hh := congrArg (fun R : Sylow 3 G => ((a : G)⁻¹) • R) he
    have hi : ((a : G)⁻¹) • P = P := hfix a⁻¹
    exact hQP (by simpa only [← mul_smul, inv_mul_cancel, one_smul, hi] using hh)⟩
  have hf : Function.Injective f := by
    intro a b h
    have he : (a : G) • Q = (b : G) • Q := congrArg Subtype.val h
    have hfixQ : ((a : G)⁻¹ * b) • Q = Q := by
      rw [mul_smul, ← he, ← mul_smul, inv_mul_cancel, one_smul]
    have hab : (a : G)⁻¹ * b ∈ (P : Subgroup G) ⊓ Subgroup.normalizer (Q : Set G) :=
      ⟨P.mul_mem (P.inv_mem a.property) b.property, Sylow.smul_eq_iff_mem_normalizer.mp hfixQ⟩
    rw [P.isPGroup'.inf_normalizer_sylow Q] at hab
    have h1 : (a : G)⁻¹ * b = 1 := by
      by_contra hn
      exact hQP (hti hn hab.1 hab.2).symm
    exact Subtype.ext (inv_mul_eq_one.mp h1)
  have hsize : Nat.card P = Nat.card {R : Sylow 3 G // R ≠ P} := by
    have he := Nat.card_congr (Equiv.optionSubtypeNe P)
    rw [Finite.card_option, h3] at he
    rw [order_three_hundred_sixty_sylow_three_card hG P]
    omega
  let e0 := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hsize⟩)
  let e := (Equiv.optionCongr e0).trans (Equiv.optionSubtypeNe P)
  refine ⟨e, rfl, ?_⟩
  intro a x
  cases x with
  | none => exact hfix a
  | some b =>
    change (a : G) • (b : G) • Q = ((a * b : P) : G) • Q
    exact (mul_smul (a : G) (b : G) Q).symm

end Erdos1160

/-- info: 'Erdos1160.order_three_hundred_sixty_simple_card_sylow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_hundred_sixty_simple_card_sylow_three

/-- info: 'Erdos1160.exists_sylow_three_regular_label_of_order_three_hundred_sixty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_sylow_three_regular_label_of_order_three_hundred_sixty

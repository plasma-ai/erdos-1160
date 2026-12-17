module

public import Erdos1160.TernaryFrattini
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Sylow two-subgroups of order-eighty-one automorphism groups

The Frattini quotient has ternary dimension at most four. Only the
elementary abelian group attains dimension four.
-/

@[expose] public section

namespace Erdos1160

/-- The elementary abelian group of order eighty-one. -/
abbrev ElementaryTernaryEightyOne := Multiplicative (Fin 4 → ZMod 3)

private theorem order_eighty_one_frattini_dimension {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 81) {d : ℕ}
    (e : (P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod 3)) :
    d ≤ 4 ∧ (d = 4 → Nonempty (P ≃* ElementaryTernaryEightyOne)) := by
  have hc : Nat.card (P ⧸ frattini P) = 3 ^ d := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin d → ZMod 3) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hd := (frattini P).card_quotient_dvd_card
  rw [hc, show Nat.card P = 3 ^ 4 from hP] at hd
  refine ⟨(Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hd, ?_⟩
  rintro rfl
  let q := QuotientGroup.mk' (frattini P)
  have hq : Function.Bijective q := (Nat.bijective_iff_surjective_and_card q).mpr
    ⟨QuotientGroup.mk'_surjective _, hP.trans hc.symm⟩
  exact ⟨(MulEquiv.ofBijective q hq).trans e⟩

private theorem ternary_sylow_two_four_le (d : ℕ) (hd : d ≤ 4)
    (T : Sylow 2 (Matrix.GeneralLinearGroup (Fin d) (ZMod 3))) :
    Nat.card T ≤ 512 ∧ (d ≤ 3 → Nat.card T ≤ 32) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [T.card_eq_multiplicity, Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
  interval_cases d <;> decide +kernel

/-- The Sylow two-part of the automorphism group is at most 512, and is at
most 32 outside the elementary abelian class of order eighty-one. -/
theorem order_eighty_one_aut_sylow_two_le {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 81) (S : Sylow 2 (MulAut P)) :
    Nat.card S ≤ 512 ∧
      (¬ Nonempty (P ≃* ElementaryTernaryEightyOne) → Nat.card S ≤ 32) := by
  have h3 : IsPGroup 3 P := IsPGroup.of_card (n := 4) hP
  obtain ⟨d, ⟨e⟩⟩ := frattini_ternary_coordinates h3
  obtain ⟨hd, he⟩ := order_eighty_one_frattini_dimension hP e
  obtain ⟨T, f, hf⟩ := frattini_sylow_two_gl_embedding h3 S e
  obtain ⟨hT, hsmall⟩ := ternary_sylow_two_four_le d hd T
  have hST := Nat.card_le_card_of_injective f hf
  refine ⟨hST.trans hT, fun hne => hST.trans (hsmall ?_)⟩
  by_contra! hlarge
  exact hne (he (by omega))

/--
info: 'Erdos1160.order_eighty_one_aut_sylow_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_eighty_one_aut_sylow_two_le

end Erdos1160

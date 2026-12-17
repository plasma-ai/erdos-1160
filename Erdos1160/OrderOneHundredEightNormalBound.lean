module

public import Erdos1160.OrderOneHundredEightNormalCount
public import Erdos1160.TernaryFrattiniRank

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private theorem card_square_one_le_of_injective {P Q : Type*} [Group P] [Group Q]
    [Finite Q] (f : P →* Q) (hf : Function.Injective f) :
    Nat.card {x : P // x ^ 2 = 1} ≤ Nat.card {x : Q // x ^ 2 = 1} := by
  let g (x : {x : P // x ^ 2 = 1}) : {x : Q // x ^ 2 = 1} :=
    ⟨f x.val, by rw [← map_pow, x.property, map_one]⟩
  exact Nat.card_le_card_of_injective g fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

private theorem budget_le_of_injective {P Q : Type*} [Group P] [Group Q] [Finite Q]
    (f : P →* Q) (hf : Function.Injective f) {a b : ℕ} (ha : Nat.card Q ≤ a)
    (hb : Nat.card {x : Q // x ^ 2 = 1} ≤ b) :
    Nat.card P + Nat.card {x : P // x ^ 2 = 1} ^ 2 ≤ a + b ^ 2 := by
  exact Nat.add_le_add ((Nat.card_le_card_of_injective f hf).trans ha)
    (Nat.pow_le_pow_left ((card_square_one_le_of_injective f hf).trans hb) 2)

/-- The two ternary matrix Sylow counts give the normal order-twenty-seven contribution. -/
theorem gWith_normal_order_twenty_seven_le_of_matrix_sylow
    (h₂ : ∃ T : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)),
      Nat.card T = 16 ∧ Nat.card {x : T // x ^ 2 = 1} = 6)
    (h₃ : ∃ T : Sylow 2 (Matrix.GeneralLinearGroup (Fin 3) (ZMod 3)),
      Nat.card T = 32 ∧ Nat.card {x : T // x ^ 2 = 1} = 12) :
    gWith HasNormalOrderTwentySeven 108 ≤ 384 := by
  classical
  apply gWith_normal_order_twenty_seven_le_of_sylow
  intro P hP
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut P) := Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut P) := default
  have hp : IsPGroup 3 P := IsPGroup.of_card (n := 3) hP
  obtain ⟨d, ⟨e⟩⟩ := frattini_ternary_coordinates hp
  obtain ⟨hd, he⟩ := order_twenty_seven_frattini_dimension hP e
  obtain ⟨T, f, hf⟩ := frattini_sylow_two_gl_embedding hp S e
  refine ⟨S, ?_⟩
  by_cases ds : d ≤ 1
  · let g := (T : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod 3))).subtype.comp f
    have hg : Function.Injective g := Subtype.val_injective.comp hf
    have hcard := card_ternary_gl_le_two_of_dim_le_one d ds
    have hsq : Nat.card {x : Matrix.GeneralLinearGroup (Fin d) (ZMod 3) // x ^ 2 = 1} ≤ 2 :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hcard
    have h := budget_le_of_injective g hg hcard hsq
    exact ⟨h.trans (by decide), fun _ => h.trans (by decide)⟩
  have h23 : d = 2 ∨ d = 3 := by omega
  rcases h23 with hd | hd
  · subst d
    obtain ⟨T', hcard, hsq⟩ := h₂
    let u := T.equiv T'
    let g := u.toMonoidHom.comp f
    have h := budget_le_of_injective g (u.injective.comp hf) hcard.le hsq.le
    exact ⟨h.trans (by decide), fun _ => h.trans (by decide)⟩
  · subst d
    obtain ⟨T', hcard, hsq⟩ := h₃
    let u := T.equiv T'
    let g := u.toMonoidHom.comp f
    have h := budget_le_of_injective g (u.injective.comp hf) hcard.le hsq.le
    refine ⟨h, fun hne => (hne ?_).elim⟩
    exact he rfl

end Erdos1160

/-- info: 'Erdos1160.gWith_normal_order_twenty_seven_le_of_matrix_sylow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_order_twenty_seven_le_of_matrix_sylow

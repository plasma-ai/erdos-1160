module

public import Erdos1160.KleinFibers

/-! # Products of involutions above a central element of order two -/

@[expose] public section

open Subgroup Finset

namespace Erdos1160.Klein

variable {H : Type} [Group H] [Finite H] [Fact (Nat.Prime 2)]
variable {P : Sylow 2 H}

abbrev LocalPairs (φ : H →* P) (t : P) :=
  {z : H × H // orderOf z.1 = 2 ∧ orderOf z.2 = 2 ∧ φ (z.1 * z.2) = t}

theorem local_pairs_card (hP : Nat.card P = 4) (ho : ∀ x : P, x ≠ 1 → orderOf x = 2)
    (t : P) (ht : t ≠ 1) (hc : t.val ∈ center H) (φ : H →* P)
    (hφ : ∀ x : P, φ x.val = x) (hk : Nat.card φ.ker = P.index) :
    Nat.card (LocalPairs φ t) = 2 * (centralizer (P : Set H)).index ^ 2 := by
  classical
  let A := {a : P // a ≠ 1 ∧ a ≠ t}
  let : Fintype A := Fintype.ofFinite A
  have ha : Nat.card A = 2 := by
    have he : {a : P | a ≠ 1 ∧ a ≠ t} = ({1, t} : Set P)ᶜ := by ext; simp
    change Nat.card {x // x ∈ {a : P | a ≠ 1 ∧ a ≠ t}} = 2
    rw [he, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_pair ht.symm]
    exact congrArg (fun n => n - 2) hP
  have hm {x : H} (hx : orderOf x = 2) : φ x ≠ 1 := by
    intro h
    have hd := φ.ker.orderOf_dvd_natCard (MonoidHom.mem_ker.mpr h)
    rw [hx, hk] at hd
    exact P.not_dvd_index hd
  let B (a : A) := Fiber φ a.val × Fiber φ (a.val⁻¹ * t)
  let e : LocalPairs φ t ≃ Σ a, B a :=
    { toFun := fun z => by
        obtain ⟨⟨x, y⟩, hx, hy, h⟩ := z
        change φ (x * y) = t at h
        rw [map_mul] at h
        have hne : φ x ≠ t := by
          intro he
          rw [← he, mul_eq_left] at h
          exact hm hy h
        exact ⟨⟨φ x, hm hx, hne⟩, ⟨x, hx, rfl⟩, ⟨y, hy, (inv_mul_eq_iff_eq_mul.mpr h.symm).symm⟩⟩
      invFun := fun z => by
        obtain ⟨a, ⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := z
        refine ⟨(x, y), hx, hy, ?_⟩
        change φ (x * y) = t
        rw [map_mul, hx', hy', mul_inv_cancel_left]
      left_inv := by rintro ⟨⟨x, y⟩, hx, hy, h⟩; rfl
      right_inv := by
        rintro ⟨⟨a, ha⟩, ⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩
        change φ x = a at hx'
        subst a
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have he (a : A) : Nat.card (B a) = (centralizer (P : Set H)).index ^ 2 := by
    have h₁ : a.val⁻¹ * t ≠ 1 := by
      intro h
      exact a.property.2 (by simpa using (inv_mul_eq_iff_eq_mul.mp h).symm)
    have h₂ : a.val⁻¹ * t ≠ t := by simpa using a.property.1
    unfold B
    rw [Nat.card_prod,
      fiber_card hP ho ht hc φ hφ a.property.1 a.property.2,
      fiber_card hP ho ht hc φ hφ h₁ h₂, pow_two]
  simp only [he, sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, ha]

end Erdos1160.Klein

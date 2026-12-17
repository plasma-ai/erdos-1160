module

public import Erdos1160.BoundedOrbitCosets
public import Erdos1160.Order7920MatchingTransport
public import Erdos1160.Classes

/-! # Counting bounded orbit multiplicities and fixed-point-free involutions -/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

theorem gWith_le_bounded_orbit_matchings {A : Type} [Group A] [Finite A]
    {k b n : ℕ} {P : FiniteGrp.{0} → Prop} (H : Fin k → Subgroup A) (z : A)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G → ∃ v : Fin k → Fin (b+1),
      let X := BoundedOrbitSpace H v
      let c := toPermHom A X z
      Nat.card X = 144 ∧ orderOf c = 5 ∧ Nat.card (Function.fixedPoints c) = 4 ∧
      ∃ t : Order7920.Mover c, Nonempty (G ≃* ↥((toPermHom A X).range ⊔ zpowers t.val.val))) :
    gWith P n ≤ (b+1)^k * 7817067139045715332031250 := by
  classical
  let V := Fin k → Fin (b+1)
  let X (v : V) := BoundedOrbitSpace H v
  let c (v : V) := toPermHom A (X v) z
  let T (v : V) := {_t : Order7920.Mover (c v) // Nat.card (X v) = 144 ∧ orderOf (c v) = 5 ∧
      Nat.card (Function.fixedPoints (c v)) = 4}
  let code (j : Σ v : V, T v) := cls (FiniteGrp.of ↥((toPermHom A (X j.1)).range ⊔ zpowers j.2.val.val.val))
  have hsub : classesWith P n ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hg, hp⟩, rfl⟩
    obtain ⟨v, hx, ho, hf, t, he⟩ := hcover G hg hp
    exact ⟨⟨v, ⟨t, hx, ho, hf⟩⟩, ((cls_eq_iff G _).mpr he).symm⟩
  have ht (v : V) : Nat.card (T v) ≤ 7817067139045715332031250 := by
    by_cases h : Nonempty (T v)
    · obtain ⟨hx, ho, hf⟩ := h.some.property
      exact (Nat.card_le_card_of_injective (fun t : T v => t.val) Subtype.val_injective).trans
        (Order7920.card_mover (c v) ho hx hf)
    · let : IsEmpty (T v) := not_nonempty_iff.mp h
      simp
  have hcard : Nat.card (Σ v : V, T v) ≤ (b+1)^k * 7817067139045715332031250 := by
    rw [Nat.card_sigma]
    exact (Finset.sum_le_sum (fun v _ => ht v)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
        Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.cast_id])
  exact (Set.ncard_le_ncard hsub (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hcard)

end Erdos1160

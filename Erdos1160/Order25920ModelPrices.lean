module

public import Erdos1160.RelabelGeneratorCensus
public import Erdos1160.LabelledActionTables
public import Erdos1160.OrderFiveMoverBudget

/-! # Fixed-actor prices for simple groups of order 25920 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order25920

abbrev OrdinaryModel (R : Type) [Group R] (d : ℕ) :=
  GeneratorModel (fun a : BoundedAction R (Option (Fin d)) (d+1) => a.val) (FiveMover false)

abbrev MarkedModel (R : Type) [Group R] (k : ℕ) :=
  GeneratorModel (fun a : BoundedAction R (Fin 39) k => optionPermAction a.val) (FiveMover true)

def SmallModel (R : Type) [Group R] (G : FiniteGrp.{0}) : Prop :=
  ∃ a : BoundedAction R (Fin 16) 16, ∃ x y : Perm (Fin 16),
    FiveMover false x ∧ FiveMover false y ∧ Nonempty (G ≃* ↥((a.val.range ⊔ zpowers x) ⊔ zpowers y))

def ordinaryPrice (d : ℕ) := genericActionBudget (d+1) * fiveBudget (d+1) / d.factorial

def freeFiveBudget := 51804144968120491069562620291816882176

def markedPrice (B : ℕ) := B * freeFiveBudget / Nat.factorial 39

theorem ordinary_model_price (R : Type) [Group R] [Finite R] (hR : Nat.card R = 81)
    {d : ℕ} (hd : d+1 ∈ ordinaryDegrees) (hn : d+1 ≤ 40) :
    gWith (OrdinaryModel R d) 25920 ≤ ordinaryPrice d := by
  let Y := Option (Fin d)
  have card : Nat.card Y = d+1 := by rw [Finite.card_option,Nat.card_fin]
  let A := BoundedAction R Y (d+1)
  let rename (z : Perm (Fin d)) (a : A) : A :=
    ⟨(MulAut.conj z.optionCongr).toMonoidHom.comp a.val,orbitCover_rename z.optionCongr a.property⟩
  have h := generator_factorial_bound (fun a : A => a.val) (FiveMover false)
    rename (fun _ _ _ => rfl) (fun z _ ht => fiveMover_conj z.optionCongr ht) 25920
  have hA := generic_action_bound R Y hR (d+1) (card ▸ hn)
  rw [card] at hA
  rw [Nat.card_fin] at h
  exact (Nat.le_div_iff_mul_le d.factorial_pos).mpr (h.trans
    (Nat.mul_le_mul hA (ordinary_five_le card hd)))

private theorem marked_model_price (R : Type) [Group R] [Finite R] (k B : ℕ)
    (hB : Nat.card (BoundedAction R (Fin 39) k) ≤ B) :
    gWith (MarkedModel R k) 25920 ≤ markedPrice B := by
  let A := BoundedAction R (Fin 39) k
  let rename (z : Perm (Fin 39)) (a : A) : A :=
    ⟨(MulAut.conj z).toMonoidHom.comp a.val,orbitCover_rename z a.property⟩
  have nat (z : Perm (Fin 39)) (a : A) (g : R) :
      MulAut.conj z.optionCongr (optionPermAction a.val g) = optionPermAction (rename z a).val g := by
    ext x
    cases x <;> rfl
  have h := generator_factorial_bound (fun a : A => optionPermAction a.val) (FiveMover true) rename
    nat (fun z _ ht => fiveMover_conj z.optionCongr ht) 25920
  rw [Nat.card_fin] at h
  exact (Nat.le_div_iff_mul_le (Nat.factorial_pos 39)).mpr (h.trans (Nat.mul_le_mul hB
    (free_five_le (Y := Option (Fin 39)) (by rw [Finite.card_option,Nat.card_fin]))))

theorem marked_non_elementary_price (R : Type) [Group R] [Finite R] (hR : Nat.card R = 81)
    (hn : ¬ Nonempty (R ≃* Multiplicative (Fin 4 → ZMod 3))) :
    gWith (MarkedModel R 39) 25920 ≤ markedPrice (nonElementaryActionBudget 39) := by
  apply marked_model_price
  simpa only [Nat.card_fin] using non_elementary_action_bound R (Fin 39) hR hn 39 (by rw [Nat.card_fin]; decide)

theorem marked_six_orbit_price (R : Type) [Group R] [Finite R] (hR : Nat.card R = 81) :
    gWith (MarkedModel R 6) 25920 ≤ markedPrice (elementaryActionBudget 6 39) := by
  apply marked_model_price
  simpa only [Nat.card_fin] using six_orbit_action_bound R (Fin 39) hR (by rw [Nat.card_fin]; decide)

theorem small_model_price (R : Type) [Group R] [Finite R] (hR : Nat.card R = 81) :
    gWith (SmallModel R) 25920 ≤ genericActionBudget 16 * fiveBudget 16 ^ 2 := by
  let A := BoundedAction R (Fin 16) 16
  let T := {x : Perm (Fin 16) // FiveMover false x}
  let f (q : A × T × T) := cls (FiniteGrp.of ↥((q.1.val.range ⊔ zpowers q.2.1.val) ⊔ zpowers q.2.2.val))
  have cover : classesWith (SmallModel R) 25920 ⊆ Set.range f := by
    rintro _ ⟨G,⟨_,a,x,y,hx,hy,he⟩,rfl⟩
    exact ⟨(a,⟨x,hx⟩,⟨y,hy⟩),((cls_eq_iff G _).mpr he).symm⟩
  have hA := generic_action_bound R (Fin 16) hR 16 (by rw [Nat.card_fin]; decide)
  rw [Nat.card_fin] at hA
  have hT : Nat.card T ≤ fiveBudget 16 := ordinary_five_le (Nat.card_fin 16) (by decide +kernel)
  calc
    _ ≤ (Set.range f).ncard := Set.ncard_le_ncard cover (Set.finite_range _)
    _ ≤ Nat.card (A × T × T) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ _ := by
      rw [Nat.card_prod,Nat.card_prod,pow_two]
      exact Nat.mul_le_mul hA (Nat.mul_le_mul hT hT)

end Erdos1160.Order25920

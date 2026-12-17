module

public import Erdos1160.SolvableOddActionRepresentatives

/-!
# Action representatives with marked generators
-/

@[expose] public section

namespace Erdos1160

/-- After normalizing the restriction to a finite solvable subgroup of odd
order, one target value for each marked generator determines the full action. -/
theorem exists_hom_representatives_of_solvable_odd_subgroup
    {Q A : Type} [Group Q] [Group A] [Finite A]
    (H : Subgroup Q) [Finite H] [Group.IsSolvable H]
    {t : ℕ} (x : Fin t → Q)
    (hgen : H ⊔ Subgroup.closure (Set.range x) = ⊤)
    (hodd : Odd (Nat.card H)) (B : ℕ)
    (hB : ∀ (p : ℕ) (S : Subgroup A), p.Prime → p ≠ 2 → IsPGroup p S → Nat.card S ≤ B) :
    ∃ I : Type, ∃ _ : Finite I, ∃ ψ : I → (Q →* A),
      Nat.card I ≤ B ^ (Nat.card H).primeFactorsList.length * Nat.card A ^ t ∧
        ∀ φ : Q →* A, ∃ i : I, ∃ u : A, (MulAut.conj u).toMonoidHom.comp φ = ψ i := by
  classical
  obtain ⟨I, hI, f, hcard, hf⟩ := exists_solvable_odd_hom_representatives H A hodd B hB
  let A₀ : Set (Q →* A) := {φ | ∃ i : I, φ.comp H.subtype = f i}
  let code (φ : A₀) : I × (Fin t → A) :=
    ⟨φ.property.choose, fun j => φ.val (x j)⟩
  have hinj : Function.Injective code := by
    intro φ ψ he
    apply Subtype.ext
    have hleft := congrArg (fun c : I × (Fin t → A) => f c.1) he
    have hrestrict : φ.val.comp H.subtype = ψ.val.comp H.subtype :=
      φ.property.choose_spec.trans (hleft.trans ψ.property.choose_spec.symm)
    have hclosure : Subgroup.closure ((H : Set Q) ∪ Set.range x) = ⊤ := by
      rw [Subgroup.closure_union, Subgroup.closure_eq, hgen]
    apply MonoidHom.eq_of_eqOn_dense hclosure
    intro y hy
    rcases hy with hy | ⟨j, rfl⟩
    · exact DFunLike.congr_fun hrestrict (⟨y, hy⟩ : H)
    · exact congrArg (fun c : I × (Fin t → A) => c.2 j) he
  let : Finite A₀ := Finite.of_injective code hinj
  refine ⟨A₀, inferInstance, Subtype.val, ?_, ?_⟩
  · calc
      _ ≤ Nat.card (I × (Fin t → A)) := Nat.card_le_card_of_injective code hinj
      _ = Nat.card I * Nat.card A ^ t := by rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
      _ ≤ B ^ (Nat.card H).primeFactorsList.length * Nat.card A ^ t :=
        Nat.mul_le_mul_right _ hcard
  · intro φ
    obtain ⟨i, u, hu⟩ := hf (φ.comp H.subtype)
    let ψ := (MulAut.conj u).toMonoidHom.comp φ
    exact ⟨⟨ψ, i, hu⟩, u, rfl⟩

end Erdos1160

/-- info: 'Erdos1160.exists_hom_representatives_of_solvable_odd_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_hom_representatives_of_solvable_odd_subgroup

module

public import Erdos1160.GroupExtensionKernelCount
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Sylow

/-!
# Counting split extensions by actions

Conjugating a prime-power action places its image in a fixed Sylow subgroup
of the kernel automorphism group. Images of a generating set bound the number
of actions into that subgroup.
-/

@[expose] public section

open CategoryTheory MulAction SemidirectProduct

open scoped Pointwise

namespace Erdos1160

/-- A finite group is a semidirect product with the specified kernel and complement. -/
def HasSplitPresentation (N Q E : FiniteGrp.{0}) : Prop :=
  ∃ φ : Q →* MulAut N, Nonempty (E ≃* N ⋊[φ] Q)

/-- Count classes of semidirect products from a finite family of action representatives. -/
theorem gWith_split_le_of_representatives (N Q : FiniteGrp.{0}) (n B : ℕ)
    (hB : ∃ A : Type, ∃ _ : Finite A, ∃ rep : A → (Q →* MulAut N),
      Nat.card A ≤ B ∧ ∀ φ : Q →* MulAut N, ∃ i, Nonempty (N ⋊[φ] Q ≃* N ⋊[rep i] Q)) :
    gWith (HasSplitPresentation N Q) n ≤ B := by
  obtain ⟨A, hA, rep, hsize, hrep⟩ := hB
  let : Finite A := hA
  let (φ : Q →* MulAut N) : Finite (N ⋊[φ] Q) :=
    Finite.of_equiv (N × Q) SemidirectProduct.equivProd.symm
  let F (i : A) := cls (FiniteGrp.of (N ⋊[rep i] Q))
  have hcover : classesWith (HasSplitPresentation N Q) n ⊆ Set.range F := by
    rintro _ ⟨E, ⟨_, φ, ⟨e⟩⟩, rfl⟩
    obtain ⟨i, ⟨u⟩⟩ := hrep φ
    exact ⟨i, ((cls_eq_iff E _).2 ⟨e.trans u⟩).symm⟩
  have h := Set.ncard_le_ncard hcover (Set.finite_range F)
  exact h.trans ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hsize)

/-- Count split extensions by summing over both kernel and complement classes. -/
theorem gWith_split_le_of_kernel_and_complement_bounds
    (k m n B : ℕ) (R : FiniteGrp.{0} → Prop)
    (hR : ∀ Q Q' : FiniteGrp.{0}, (Q' ≃* Q) → R Q → R Q')
    (hB : ∀ N Q : FiniteGrp.{0}, Nat.card N = k → Nat.card Q = m → R Q →
      gWith (HasSplitPresentation N Q) n ≤ B) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = k ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = m ∧ R Q ∧ HasSplitPresentation N Q E) n ≤
      g k * (g m * B) := by
  apply gWith_by_kernel_le
  · rintro N N' E e ⟨Q, hQ, hr, φ, ⟨u⟩⟩
    exact ⟨Q, hQ, hr, _, ⟨u.trans (SemidirectProduct.congr' e.symm (MulEquiv.refl Q))⟩⟩
  · intro N hN
    apply gWith_by_kernel_le
    · rintro Q Q' E e ⟨hr, φ, ⟨u⟩⟩
      exact ⟨hR Q Q' e hr, _, ⟨u.trans (SemidirectProduct.congr' (MulEquiv.refl N) e.symm)⟩⟩
    · intro Q hQ
      by_cases hq : R Q
      · simpa only [hq, true_and] using hB N Q hN hQ hq
      · simp [gWith, hq]

/-- For a single specified complement type, sum only over classes of kernels. -/
theorem gWith_split_le_of_fixed_complement_bound (Q : FiniteGrp.{0}) (k n B : ℕ)
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = k → gWith (HasSplitPresentation N Q) n ≤ B) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ HasSplitPresentation N Q E) n ≤ g k * B := by
  apply gWith_by_kernel_le
  · rintro N N' E e ⟨φ, ⟨u⟩⟩
    exact ⟨_, ⟨u.trans (SemidirectProduct.congr' e.symm (MulEquiv.refl Q))⟩⟩
  · exact hB

/-- A homomorphism is determined by its values on a minimum generating set. -/
theorem card_monoidHom_le_card_pow_rank {G H : Type*} [Group G] [Finite G] [Group H] [Finite H] :
    Nat.card (G →* H) ≤ Nat.card H ^ Group.rank G := by
  classical
  obtain ⟨S, hcard, hgen⟩ := Group.rank_spec G
  let restrict (f : G →* H) (s : S) := f s
  have hi : Function.Injective restrict := by
    intro f g h
    exact MonoidHom.eq_of_eqOn_dense hgen fun x hx => congrFun h ⟨x, hx⟩
  simpa only [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe, hcard]
    using Nat.card_le_card_of_injective restrict hi

/-- A fixed Sylow automorphism subgroup meets every action type of a prime-power group. -/
theorem exists_sylow_action_representatives {N Q : Type*} [Group N] [Finite N] [Group Q]
    {q : ℕ} [Fact q.Prime] (hQ : IsPGroup q Q) (S : Sylow q (MulAut N))
    (φ : Q →* MulAut N) :
    ∃ ψ : Q →* S, Nonempty (N ⋊[φ] Q ≃* N ⋊[(S : Subgroup (MulAut N)).subtype.comp ψ] Q) := by
  classical
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hr : IsPGroup q φ.range := hQ.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  obtain ⟨T, hT⟩ := hr.exists_le_sylow
  obtain ⟨a, ha⟩ := exists_smul_eq (MulAut N) T S
  have hMap := congrArg (fun U : Sylow q (MulAut N) => (U : Subgroup (MulAut N))) ha
  rw [Sylow.coe_subgroup_smul] at hMap
  let χ := (MulAut.conj a).toMonoidHom.comp φ
  have hχ : χ.range ≤ S := by
    change ((MulAut.conj a).toMonoidHom.comp φ).range ≤ S
    rw [MonoidHom.range_comp]
    change (T : Subgroup (MulAut N)).map (MulAut.conj a).toMonoidHom = S at hMap
    exact hMap ▸ Subgroup.map_mono hT
  let ψ := χ.codRestrict S (fun x => hχ ⟨x, rfl⟩)
  have hcomp : (S : Subgroup (MulAut N)).subtype.comp ψ = χ := by
    ext x
    rfl
  exact ⟨ψ, by
    rw [hcomp]
    exact ⟨SemidirectProduct.congr' a (MulEquiv.refl Q)⟩⟩

/-- A Sylow subgroup size and a generating bound for the complement give
an upper bound for split extensions of each fixed kernel and complement. -/
theorem gWith_split_le_of_sylow_aut (N Q : FiniteGrp.{0}) (n b d : ℕ)
    {q : ℕ} [Fact q.Prime] (hQ : IsPGroup q Q) (hrank : Group.rank Q ≤ d)
    (S : Sylow q (MulAut N)) (hS : Nat.card S ≤ b) (hb : 0 < b) :
    gWith (HasSplitPresentation N Q) n ≤ b ^ d := by
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (Q →* S) := Finite.of_injective
    (fun f : Q →* S => (f : Q → S)) DFunLike.coe_injective
  apply gWith_split_le_of_representatives N Q n (b ^ d)
  refine ⟨Q →* S, inferInstance, (S : Subgroup (MulAut N)).subtype.comp, ?_, exists_sylow_action_representatives hQ S⟩
  exact card_monoidHom_le_card_pow_rank.trans
    ((Nat.pow_le_pow_left hS _).trans (Nat.pow_le_pow_right hb hrank))

end Erdos1160

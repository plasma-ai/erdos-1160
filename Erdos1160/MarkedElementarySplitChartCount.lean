module

public import Erdos1160.ElementaryExtensionChartCount

/-!
# Counting marked semidirect products from elementary extension data

An ordered word chart transports the complement action when it agrees on
the chosen lifts and is trivial on the kernel.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- Actions trivial on the kernel agree on elements with the same quotient value. -/
theorem elementary_chart_action_eq_of_rightHom_eq {N E Q K : Type*}
    [Group N] [Group E] [Group Q] [Group K] (S : GroupExtension N E Q)
    (φ : E →* K) (hφ : ∀ z, φ (S.inl z) = 1) {x y : E}
    (hxy : S.rightHom x = S.rightHom y) : φ x = φ y := by
  have hker : S.rightHom.ker ≤ φ.ker := by
    rw [← S.range_inl_eq_ker_rightHom]
    rintro _ ⟨z, rfl⟩
    exact hφ z
  let ψ := S.rightHom.liftOfSurjective S.rightHom_surjective ⟨φ, hker⟩
  simpa only [ψ, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply] using congrArg ψ hxy

/-- Matching square, swap, and character values on the lifts determine
the isomorphism class of the semidirect product. -/
theorem semidirect_mulEquiv_of_same_marked_elementary_lifts {N E F Q K ι : Type*}
    [Group N] [Group E] [Group F] [Group Q] [Group K] [LinearOrder ι]
    (S : GroupExtension N E Q) (T : GroupExtension N F Q) (x : ι → E) (y : ι → F)
    (hact : ∀ i, S.conjAct (x i) = T.conjAct (y i))
    (hsq : ∀ i, ∃ k : N, x i ^ 2 = S.inl k ∧ y i ^ 2 = T.inl k)
    (hswap : ∀ i j, i < j → ∃ k : N,
      x j * x i = S.inl k * (x i * x j) ∧ y j * y i = T.inl k * (y i * y j))
    (hS : Function.Bijective (elementaryExtensionWord S x))
    (hT : Function.Bijective (elementaryExtensionWord T y))
    (φ : E →* MulAut K) (ψ : F →* MulAut K)
    (hφ : ∀ z, φ (S.inl z) = 1) (hψ : ∀ z, ψ (T.inl z) = 1)
    (hmark : ∀ i, φ (x i) = ψ (y i)) : Nonempty ((K ⋊[φ] E) ≃* (K ⋊[ψ] F)) := by
  obtain ⟨e, he⟩ := exists_mulEquiv_of_same_elementary_lifts S T x y hact hsq hswap hS hT
  have ha (g : E) : φ g = ψ (e g) := by
    obtain ⟨⟨k, w⟩, rfl⟩ := hS.2 g
    rw [he]
    simp only [elementaryExtensionWord, map_mul, hφ, hψ, one_mul, map_list_prod, List.map_map,
      Function.comp_def, hmark]
  exact ⟨SemidirectProduct.congr (MulEquiv.refl K) e (fun g => by rw [ha g]; rfl)⟩

/-- A finite code of lift data bounds the number of marked semidirect
products represented by those charts. -/
theorem gWith_marked_elementary_split_codes_le {N Q K ι D : Type}
    [Group N] [Group Q] [Group K] [LinearOrder ι] [Finite D]
    (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (act : D → ι → MulAut N) (sq : D → ι → N)
    (swap : D → ElementarySwapPosition ι → N) (mark : D → ι → MulAut K)
    (hP : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G →
      ∃ (E : FiniteGrp.{0}) (φ : E →* MulAut K) (S : GroupExtension N E Q) (x : ι → E) (d : D),
        Nonempty (G ≃* K ⋊[φ] E) ∧ Function.Bijective (elementaryExtensionWord S x) ∧
        (∀ i, S.conjAct (x i) = act d i) ∧ (∀ i, x i ^ 2 = S.inl (sq d i)) ∧
        (∀ p : ElementarySwapPosition ι,
          x p.val.2 * x p.val.1 = S.inl (swap d p) * (x p.val.1 * x p.val.2)) ∧
        (∀ z, φ (S.inl z) = 1) ∧ ∀ i, φ (x i) = mark d i) :
    gWith P n ≤ Nat.card D := by
  classical
  let C := classesWith P n
  let : Finite C := (classesWith_finite P n).to_subtype
  have hrep (c : C) : ∃ G : FiniteGrp.{0}, Nat.card G = n ∧ P G ∧ cls G = c.val := by
    obtain ⟨G, ⟨hG, hPG⟩, hcls⟩ := c.property
    exact ⟨G, hG, hPG, hcls⟩
  choose G hG hPG hcls using hrep
  choose E φ S x d hsplit hbij hact hsq hswap hker hmark using fun c => hP (G c) (hG c) (hPG c)
  have hd : Function.Injective d := by
    intro c c' h
    obtain ⟨e⟩ := semidirect_mulEquiv_of_same_marked_elementary_lifts (S c) (S c') (x c) (x c')
      (fun i => (hact c i).trans ((h ▸ hact c' i).symm))
      (fun i => ⟨sq (d c) i, hsq c i, by rw [h]; exact hsq c' i⟩)
      (fun i j hij => ⟨swap (d c) ⟨(i, j), hij⟩, hswap c ⟨(i, j), hij⟩,
        by rw [h]; exact hswap c' ⟨(i, j), hij⟩⟩)
      (hbij c) (hbij c') (φ c) (φ c') (hker c) (hker c')
      (fun i => (hmark c i).trans ((h ▸ hmark c' i).symm))
    obtain ⟨e₁⟩ := hsplit c
    obtain ⟨e₂⟩ := hsplit c'
    apply Subtype.ext
    exact (hcls c).symm.trans (((cls_eq_iff _ _).2 ⟨e₁.trans (e.trans e₂.symm)⟩).trans (hcls c'))
  exact (Nat.card_coe_set_eq _).symm.trans_le (Nat.card_le_card_of_injective d hd)

end Erdos1160

/-- info: 'Erdos1160.gWith_marked_elementary_split_codes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_marked_elementary_split_codes_le

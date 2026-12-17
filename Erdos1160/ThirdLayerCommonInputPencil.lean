module

public import Erdos1160.SecondLayerSquareMap
import Erdos1160.HigmanBinaryRankOneFactor
import Erdos1160.HigmanBinaryRankOnePencil
import Erdos1160.HigmanJacobiCommonOutput
import Mathlib.LinearAlgebra.Pi

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

private theorem binary_value_cases : ∀ z : 𝔽₂, z = 0 ∨ z = 1 := by decide +kernel

private theorem binary_evaluation_one {V : Type*} [AddCommGroup V] [Module 𝔽₂ V]
    (a : V →ₗ[𝔽₂] 𝔽₂) (ha : a ≠ 0) : ∃ x, a x = 1 := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp ha
  exact ⟨x, (binary_value_cases (a x)).resolve_left hx⟩

private theorem binary_evaluation_one_zero {V : Type*} [AddCommGroup V] [Module 𝔽₂ V]
    (a a' : V →ₗ[𝔽₂] 𝔽₂) (ha : a ≠ 0) (h : a ≠ a') :
    ∃ x, a x = 1 ∧ a' x = 0 := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp h
  rcases binary_value_cases (a x) with h₀ | h₁
  · have hx' : a' x = 1 :=
      (binary_value_cases (a' x)).resolve_left (fun h' => hx (h₀.trans h'.symm))
    obtain ⟨y, hy⟩ := binary_evaluation_one a ha
    rcases binary_value_cases (a' y) with hy' | hy'
    · exact ⟨y, hy, hy'⟩
    · exact ⟨y + x, by simp [hy, h₀], by simp [hy', hx', show (1 : 𝔽₂) + 1 = 0 by decide]⟩
  · exact ⟨x, h₁, (binary_value_cases (a' x)).resolve_right (fun h' => hx (h₁.trans h'.symm))⟩

/-- If each scalar projection of a nonzero binary pencil has rank at most one,
a spanning square map and the commutator diagonal identity force a common
input functional. The other factor has the same span as the pencil values. -/
theorem binary_rankOne_pencil_common_input_of_diagonal {V W : Type*} {m : ℕ}
    [AddCommGroup V] [Module 𝔽₂ V] [FiniteDimensional 𝔽₂ V]
    [AddCommGroup W] [Module 𝔽₂ W]
    (c : V →ₗ[𝔽₂] W →ₗ[𝔽₂] (Fin m → 𝔽₂)) (hc : c ≠ 0)
    (hRank : ∀ ℓ : (Fin m → 𝔽₂) →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.compr₂ ℓ).range ≤ 1)
    (q : V → W) (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)
    (hquad : ∀ x y, q (x + y) = q x + q y + β x y) (hdiag : ∀ x, c x (q x) = 0)
    (hspan : Submodule.span 𝔽₂ (Set.range q) = ⊤) :
    ∃ (a : V →ₗ[𝔽₂] 𝔽₂), a ≠ 0 ∧ ∃ b : W →ₗ[𝔽₂] (Fin m → 𝔽₂),
      (∀ v w, c v w = a v • b w) ∧
      b.range = Submodule.span 𝔽₂ (Set.range (fun p : V × W => c p.1 p.2)) := by
  have hproj : ∃ i : Fin m, c.compr₂ (LinearMap.proj i) ≠ 0 := by
    by_contra! h
    apply hc
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    funext i
    exact congrArg (fun f : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂ => f x y) (h i)
  obtain ⟨i, hi⟩ := hproj
  let ℓ₀ : (Fin m → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ := LinearMap.proj i
  have hone (ℓ : (Fin m → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) (hℓ : c.compr₂ ℓ ≠ 0) :
      Module.finrank 𝔽₂ (c.compr₂ ℓ).range = 1 := by
    have hle := hRank ℓ
    by_contra hn
    have he := Submodule.finrank_eq_zero.mp
      (show Module.finrank 𝔽₂ (c.compr₂ ℓ).range = 0 by omega)
    exact hℓ (LinearMap.range_eq_bot.mp he)
  obtain ⟨a, b₀, ha, hb₀, h₀⟩ := exists_binary_rankOne_factors (c.compr₂ ℓ₀) (hone ℓ₀ hi)
  obtain ⟨v₀, hv₀⟩ := binary_evaluation_one a ha
  have hspan' : Submodule.span 𝔽₂ (Set.range q ∪ Set.range (fun p : V × V => β p.1 p.2)) = ⊤ :=
    top_unique (by rw [← hspan]; exact Submodule.span_mono Set.subset_union_left)
  have hcommon (ℓ : (Fin m → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) (x : V) (y : W) :
      ℓ (c x y) = a x * ℓ (c v₀ y) := by
    by_cases hzero : c.compr₂ ℓ = 0
    · have hz (u : V) : ℓ (c u y) = 0 :=
        congrArg (fun f : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂ => f u y) hzero
      rw [hz, hz, mul_zero]
    · obtain ⟨a', b', ha', hb', h'⟩ := exists_binary_rankOne_factors (c.compr₂ ℓ) (hone ℓ hzero)
      have hsum : a.smulRight b₀ + a'.smulRight b' = c.compr₂ (ℓ₀ + ℓ) := by
        rw [h₀, h']
        apply LinearMap.ext
        intro u
        apply LinearMap.ext
        intro z
        rfl
      have he (u : V) (z : W) : ℓ (c u z) = a' u * b' z :=
        (congrArg (fun f : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂ => f u z) h').symm
      have hsame : a = a' := by
        obtain h | h := binary_rankOne_pencil_eq_factors a a' b₀ b' ha ha' hb₀ hb'
          (by rw [hsum]; exact hRank (ℓ₀ + ℓ))
        · exact h
        · by_contra hne
          subst b'
          let A := a.prod a'
          obtain ⟨u, hu, hu'⟩ := binary_evaluation_one_zero a a' ha hne
          obtain ⟨t, ht', ht⟩ := binary_evaluation_one_zero a' a ha' (Ne.symm hne)
          have hAu : A u = (1, 0) := Prod.ext hu hu'
          have hAt : A t = (0, 1) := Prod.ext ht ht'
          have hAut : A (u + t) = (1, 1) := by rw [map_add, hAu, hAt]; rfl
          have hd (x : V) : b₀ (q x) • A x = 0 := by
            have hd₀ : a x * b₀ (q x) = 0 := by
              change (a.smulRight b₀) x (q x) = 0
              rw [h₀, LinearMap.compr₂_apply, hdiag, map_zero]
            have hd₁ : a' x * b₀ (q x) = 0 := by
              change (a'.smulRight b₀) x (q x) = 0
              rw [h', LinearMap.compr₂_apply, hdiag, map_zero]
            exact Prod.ext ((mul_comm _ _).trans hd₀) ((mul_comm _ _).trans hd₁)
          exact hb₀ (common_output_eq_zero_of_diagonal A b₀ q β hquad hd hspan'
            (by rw [hAu]; decide) (by rw [hAt]; decide) (by rw [hAut]; decide))
      rw [he, he, ← hsame, hv₀, one_mul]
  let b := c v₀
  have hfac (x : V) (y : W) : c x y = a x • b y := by
    funext j
    exact hcommon (LinearMap.proj j) x y
  refine ⟨a, ha, b, hfac, le_antisymm ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact Submodule.subset_span ⟨(v₀, y), rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨a x • y, by rw [map_smul, ← hfac]⟩

/-- A group commutator pairing whose scalar projections all have rank at most
one has a single common upper functional whenever it has nonzero image. -/
theorem thirdLayer_rankOne_pencil_common_input {G : Type*} [Group G] [Finite G] {m : ℕ}
    (φ : Multiplicative (Fin m → 𝔽₂) →* G) (hφ : Function.Injective φ) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (c : W →ₗ[𝔽₂] V →ₗ[𝔽₂] (Fin m → 𝔽₂)),
      (∀ (y : R) (x : G), φ (Multiplicative.ofAdd (c (w y) (v x))) = ⁅(y : G), x⁆) →
      (∀ ℓ : (Fin m → 𝔽₂) →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.flip.compr₂ ℓ).range ≤ 1) →
      (Submodule.span 𝔽₂ (Set.range (fun p : W × V => c p.1 p.2)) ≠ ⊥) →
      ∃ (a : V →ₗ[𝔽₂] 𝔽₂), a ≠ 0 ∧ ∃ b : W →ₗ[𝔽₂] (Fin m → 𝔽₂),
        (∀ y x, c y x = a x • b y) ∧
        b.range = Submodule.span 𝔽₂ (Set.range (fun p : W × V => c p.1 p.2)) := by
  dsimp only
  intro c hc hRank hspan
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let v (x : G) : V := Additive.ofMul (qV ⟨x, mem_top x⟩)
  let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : FiniteDimensional 𝔽₂ V := Module.Finite.of_finite
  have hcne : c.flip ≠ 0 := by
    intro h
    apply hspan
    apply le_antisymm ?_ bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨y, x⟩, rfl⟩
    have he : c y x = 0 := congrArg (fun f : V →ₗ[𝔽₂] W →ₗ[𝔽₂] (Fin m → 𝔽₂) => f x y) h
    change c y x ∈ (⊥ : Submodule 𝔽₂ (Fin m → 𝔽₂))
    rw [he]
    exact Submodule.zero_mem _
  obtain ⟨q, β, hq, _, _, hquad, hqspan⟩ := exists_secondLayer_square_polarization G
  have hdiag (x : V) : c.flip x (q x) = 0 := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) x.toMul
    have hx : v g = x := by
      change Additive.ofMul (qV g) = x
      rw [hg, ofMul_toMul]
    rw [← hx, hq]
    let r : R := ⟨(g : G) ^ 2, square_mem_exponentTwoLayer (mem_top (g : G))⟩
    apply Multiplicative.ofAdd.injective
    apply hφ
    change φ (Multiplicative.ofAdd (c (w r) (v g))) = φ 1
    rw [hc, map_one]
    exact ((Commute.refl (g : G)).pow_left 2).commutator_eq
  obtain ⟨a, ha, b, hfac, hrange⟩ :=
    binary_rankOne_pencil_common_input_of_diagonal c.flip hcne hRank q β hquad hdiag hqspan
  refine ⟨a, ha, b, fun y x => hfac x y, hrange.trans ?_⟩
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨(y, x), rfl⟩
  · rintro _ ⟨⟨y, x⟩, rfl⟩
    exact ⟨(x, y), rfl⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.binary_rankOne_pencil_common_input_of_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.binary_rankOne_pencil_common_input_of_diagonal

/-- info: 'Erdos1160.Higman.thirdLayer_rankOne_pencil_common_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.thirdLayer_rankOne_pencil_common_input

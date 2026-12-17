module

public import Erdos1160.HigmanSimsBinaryScalarJacobi
public import Erdos1160.HigmanSimsDecomposableProfile
import all Erdos1160.PrimeTriangularPresentation
import Erdos1160.HigmanSimsAllOrdinaryGeneration
import Erdos1160.HigmanSimsDefectExactPivotGeneration
import Erdos1160.HigmanBinaryRankOneFactor
import Erdos1160.HigmanBinaryRankOnePencil
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank-one mixed actions on an elementary third ordinary layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

private theorem common_factors {ι A B : Type*} (i₀ : ι) (a : ι → A) (b : ι → B)
    (h : ∀ i j, a i = a j ∨ b i = b j) :
    (∀ i, a i = a i₀) ∨ (∀ i, b i = b i₀) := by
  by_cases ha : ∀ i, a i = a i₀
  · exact Or.inl ha
  right
  push Not at ha
  obtain ⟨j, hj⟩ := ha
  have hb := (h j i₀).resolve_left hj
  intro i
  rcases h i i₀ with hi | hi
  · exact ((h i j).resolve_left (hi ▸ hj.symm)).trans hb
  · exact hi

private theorem surjective_of_basis_in_range {n : ℕ} {V : Type*} [AddCommGroup V] [Module 𝔽₂ V]
    (f : V →ₗ[𝔽₂] (Fin n → 𝔽₂)) (x : Fin n → V) (hx : ∀ i, f (x i) = Pi.basisFun 𝔽₂ _ i) :
    Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← (Pi.basisFun 𝔽₂ (Fin n)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨x i, hx i⟩

private theorem binary_one_of_ne_zero {v : 𝔽₂} (hv : v ≠ 0) : v = 1 :=
  ((show ∀ u : 𝔽₂, u = 0 ∨ u = 1 by decide) v).resolve_left hv

namespace SimsOuterProfile.Witness

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type*} [Group G] [Finite G]
variable {W : P.Witness G} {D : W.BinaryLeadingData}
variable (J : ∀ t, W.BinaryScalarJacobiData D t)

private noncomputable abbrev upperPivot (i : Fin (P.layout.layerSize 3)) : SimsBinaryLayer P 1 :=
  Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.thirdSite i).2)

private noncomputable abbrev lowerPivot (i : Fin (P.layout.layerSize 3)) : SimsBinaryLayer P 2 :=
  Pi.basisFun 𝔽₂ _ (P.sites.thirdSite i).1

/-- Each prescribed third pivot gives the whole corresponding coordinate vector
of mixed entries. -/
private theorem mixedJacobi_pivot (i t : Fin (P.layout.layerSize 3)) :
    (J t).action (upperPivot i) (lowerPivot i) = if t = i then 1 else 0 := by
  have h := (J t).entry (P.sites.thirdSite i).1 (P.sites.core (P.sites.thirdSite i).2)
  change ((J t).action (upperPivot i) (lowerPivot i)).val =
    W.chart.bracket (P.layout.locate 2 (P.sites.thirdSite i).1) (P.sites.mark (P.sites.thirdSite i).2)
      (P.layout.locate 3 t) at h
  rw [W.third i] at h
  by_cases ht : t = i
  · subst t; simp only [ite_true] at h ⊢; exact ZMod.val_injective 2 (h.trans (by decide))
  · have hn : P.layout.locate 3 t ≠ P.layout.locate 3 i := fun e => ht ((P.layout.locate 3).injective e)
    simp [ht, hn] at h ⊢
    exact ZMod.val_injective 2 (by simpa using h)

private theorem decomposable_of_kernel {q : ℕ} (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1))
    (hα : α ≠ 0) (b : SimsBinaryLayer P 2 →ₗ[𝔽₂] (Fin q → 𝔽₂)) (hs : Function.Surjective b)
    (hk : ∀ x y, α x = 0 → α y = 0 → b (D.pairing x y) = 0) :
    HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable q := by
  obtain ⟨x, hx⟩ := exists_binary_evaluation_one α hα
  have h := D.hasDecomposableFirstTable_of_hyperplane α x hx b.ker hk
  have hr := b.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hr
  simp only [SimsBinaryLayer, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  change q + Module.finrank 𝔽₂ b.ker = P.layout.layerSize 2 at hr
  rwa [show P.layout.layerSize 2 - Module.finrank 𝔽₂ b.ker = q by omega] at h

private theorem kernel_of_jacobi {t : Fin (P.layout.layerSize 3)}
    (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1)) (b : Module.Dual 𝔽₂ (SimsBinaryLayer P 2))
    (hα : α ≠ 0) (hfac : α.smulRight b = (J t).action) :
    ∀ x y, α x = 0 → α y = 0 → b (D.pairing x y) = 0 := by
  obtain ⟨z, hz⟩ := exists_binary_evaluation_one α hα
  intro x y hx hy
  have hj := (J t).jacobi x y z
  simpa [← hfac, hz, hx, hy] using hj

private theorem decomposable_of_one {t : Fin (P.layout.layerSize 3)}
    (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1)) (b : Module.Dual 𝔽₂ (SimsBinaryLayer P 2))
    (hα : α ≠ 0) (hb : b ≠ 0) (hf : α.smulRight b = (J t).action) :
    HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable 1 := by
  let f := LinearMap.pi fun _ : Fin 1 => b
  obtain ⟨w, hw⟩ := exists_binary_evaluation_one b hb
  apply decomposable_of_kernel α hα f (surjective_of_basis_in_range f (fun _ => w) ?_)
  · intro x y hx hy
    ext i
    exact kernel_of_jacobi J α b hα hf x y hx hy
  · intro i
    ext j
    simp [f, hw, Pi.basisFun_apply, Subsingleton.elim j i]

/-- If the binary coordinate actions and their pairwise sums all have rank at
most one, either the stored first table contains one independent decomposable
form for every third mark, or the third layer has at most two marks and the
first table still contains one decomposable form. -/
theorem decomposable_or_two_of_rankOneMixed
    (ht : 0 < P.layout.layerSize 3)
    (hr : ∀ i, Module.finrank 𝔽₂ (J i).action.range ≤ 1)
    (hpair : ∀ i j, Module.finrank 𝔽₂ ((J i).action + (J j).action).range ≤ 1) :
    ((∃ (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1)) (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3),
        α ≠ 0 ∧ Function.Surjective B ∧ ∀ i x y, (J i).action x y = α x * B y i) ∧
      HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (P.layout.layerSize 3)) ∨
    ((∃ (b : Module.Dual 𝔽₂ (SimsBinaryLayer P 2)) (A : SimsBinaryLayer P 1 →ₗ[𝔽₂] SimsBinaryLayer P 3),
        b ≠ 0 ∧ Function.Surjective A ∧ ∀ i x y, (J i).action x y = A x i * b y) ∧
      P.layout.layerSize 3 ≤ 2 ∧ HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable 1) := by
  classical
  let n := P.layout.layerSize 3
  let i₀ : Fin n := ⟨0, ht⟩
  have hone (i : Fin n) : Module.finrank 𝔽₂ (J i).action.range = 1 := by
    have h := hr i
    by_contra! hn
    have he := Submodule.finrank_eq_zero.mp (show Module.finrank 𝔽₂ (J i).action.range = 0 by omega)
    exact (J i).nonzero (LinearMap.range_eq_bot.mp he)
  choose α b hα hb hf using fun i : Fin n => exists_binary_rankOne_factors (J i).action (hone i)
  have hp (i j : Fin n) := binary_rankOne_pencil_eq_factors (α i) (α j) (b i) (b j)
    (hα i) (hα j) (hb i) (hb j) (by rw [hf, hf]; exact hpair i j)
  have hval (i : Fin n) (x y) : α i x * b i y = (J i).action x y :=
    congrArg (fun f : SimsBinaryLayer P 1 →ₗ[𝔽₂] Module.Dual 𝔽₂ (SimsBinaryLayer P 2) => f x y) (hf i)
  have hdelta (i j : Fin n) : α j (upperPivot i) * b j (lowerPivot i) = if j = i then 1 else 0 :=
    (hval j _ _).trans (mixedJacobi_pivot J i j)
  rcases common_factors i₀ α b hp with hA | hB
  · left
    let B := LinearMap.pi b
    have hsurj : Function.Surjective B := by
      apply surjective_of_basis_in_range B lowerPivot
      intro i
      funext j
      have hself := hdelta i i
      have hj := hdelta i j
      have ha1 : α i (upperPivot i) = 1 := binary_one_of_ne_zero fun h => by
        rw [h, zero_mul, ite_eq_left rfl] at hself
        exact zero_ne_one hself
      rw [(hA j).trans (hA i).symm, ha1, one_mul] at hj
      simpa only [B, LinearMap.pi_apply, Pi.basisFun_apply, Pi.single_apply] using hj
    refine ⟨⟨α i₀, B, hα _, hsurj, fun i x y => ?_⟩, ?_⟩
    · simpa only [B, LinearMap.pi_apply, hA i] using (hval i x y).symm
    apply decomposable_of_kernel (α i₀) (hα _) B hsurj
    intro x y hx hy
    funext j
    exact kernel_of_jacobi J (α j) (b j) (hα j) (hf j) x y (by rwa [hA]) (by rwa [hA])
  · right
    let A := LinearMap.pi α
    have hsurj : Function.Surjective A := by
      apply surjective_of_basis_in_range A upperPivot
      intro i
      funext j
      have hself := hdelta i i
      have hj := hdelta i j
      have hb1 : b i (lowerPivot i) = 1 := binary_one_of_ne_zero fun h => by
        rw [h, mul_zero, ite_eq_left rfl] at hself
        exact zero_ne_one hself
      rw [(hB j).trans (hB i).symm, hb1, mul_one] at hj
      simpa only [A, LinearMap.pi_apply, Pi.basisFun_apply, Pi.single_apply] using hj
    refine ⟨⟨b i₀, A, hb _, hsurj, fun i x y => ?_⟩, ?_,
      decomposable_of_one J (α i₀) (b i₀) (hα _) (hb _) (hf _)⟩
    · simpa only [A, LinearMap.pi_apply, hB i] using (hval i x y).symm
    obtain ⟨x, y, hxy⟩ : ∃ x y, b i₀ (D.pairing x y) = 1 := by
      by_contra! hn
      apply hb i₀
      apply (Pi.basisFun 𝔽₂ _).ext
      intro j
      have he := hn (Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.a j))) (Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.b j)))
      rw [D.pivot] at he
      exact ((show ∀ u : 𝔽₂, u = 0 ∨ u = 1 by decide) _).resolve_right he
    let T : (𝔽₂ × 𝔽₂) →ₗ[𝔽₂] (Fin n → 𝔽₂) := (LinearMap.id.smulRight (A x)).coprod (LinearMap.id.smulRight (A y))
    have hT : Function.Surjective T := by
      intro u
      obtain ⟨z, rfl⟩ := hsurj u
      refine ⟨(b i₀ (D.pairing y z), b i₀ (D.pairing z x)), ?_⟩
      funext j
      have hj := (J j).jacobi x y z
      rw [← hval, ← hval, ← hval, hB j, hxy, mul_one] at hj
      change b i₀ (D.pairing y z) * α j x + b i₀ (D.pairing z x) * α j y = α j z
      have htwo : (2 : 𝔽₂) = 0 := by decide
      linear_combination hj - (α j z) * htwo
    have hdim := LinearMap.finrank_le_finrank_of_surjective hT
    simpa [n, Module.finrank_prod] using hdim


/-- The coordinate actions give the full vector-valued mixed table in the
stored bases of the first three ordinary layers. -/
noncomputable def mixedJacobiAction : SimsBinaryLayer P 1 →ₗ[𝔽₂] SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3 where
  toFun x := LinearMap.pi fun t => (J t).action x
  map_add' x y := by apply LinearMap.ext; intro w; funext i; exact congrArg (fun b : Module.Dual 𝔽₂ (SimsBinaryLayer P 2) => b w) ((J i).action.map_add x y)
  map_smul' a x := by apply LinearMap.ext; intro w; funext i; exact congrArg (fun b : Module.Dual 𝔽₂ (SimsBinaryLayer P 2) => b w) ((J i).action.map_smul a x)

theorem mixedJacobiAction_entry (p : Fin (P.layout.layerSize 2)) (q : Fin (P.layout.layerSize 1))
    (t : Fin (P.layout.layerSize 3)) :
    ((mixedJacobiAction J (Pi.basisFun 𝔽₂ _ q) (Pi.basisFun 𝔽₂ _ p)) t).val =
      W.chart.bracket (P.layout.locate 2 p) (P.layout.locate 1 q) (P.layout.locate 3 t) := (J t).entry p q

/-- The scalar is one coordinate or a sum of two distinct coordinates in the
stored third-layer basis. -/
def IsSingleOrPairMixedProjection (P : SimsOuterProfile m d c) (ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3)) : Prop :=
  let π (i : Fin (P.layout.layerSize 3)) : Module.Dual 𝔽₂ (SimsBinaryLayer P 3) := LinearMap.proj i
  (∃ i, ℓ = π i) ∨ ∃ i j, i < j ∧ ℓ = π i + π j

private theorem mixed_scalar_le_one
    (h : ∀ ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3), IsSingleOrPairMixedProjection P ℓ → Module.finrank 𝔽₂ ((mixedJacobiAction J).compr₂ ℓ).range ≤ 1) :
    (∀ i, Module.finrank 𝔽₂ (J i).action.range ≤ 1) ∧
      (∀ i j, Module.finrank 𝔽₂ ((J i).action + (J j).action).range ≤ 1) := by
  constructor
  · intro i
    have he : (mixedJacobiAction J).compr₂ (LinearMap.proj i) = (J i).action := by ext; rfl
    rw [← he]
    exact h (LinearMap.proj i) (Or.inl ⟨i, rfl⟩)
  · intro i j
    let π (k : Fin (P.layout.layerSize 3)) : Module.Dual 𝔽₂ (SimsBinaryLayer P 3) := LinearMap.proj k
    have he : (mixedJacobiAction J).compr₂ (π i + π j) = (J i).action + (J j).action := by
      ext; rfl
    rw [← he]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact h _ (Or.inr ⟨i, j, hij, rfl⟩)
    · have hz : π i + π i = 0 := by
        apply LinearMap.ext
        intro v
        change v i + v i = 0
        rw [← two_mul, show (2 : 𝔽₂) = 0 by decide, zero_mul]
      rw [hz, show (mixedJacobiAction J).compr₂ (0 : Module.Dual 𝔽₂ (SimsBinaryLayer P 3)) = 0 by ext; rfl, LinearMap.range_eq_bot.mpr rfl, finrank_bot]
      decide
    · exact h _ (Or.inr ⟨j, i, hji, add_comm _ _⟩)

attribute [local instance] simsReadLayerCommGroup

/-- Binary first-layer radices force binary radices in every ordinary layer
of weight at least three. The successor is generated by brackets with the
first layer, and adjoining an element of order at most two has index at most two. -/
theorem higher_radix_one_of_binaryFirst [Group.IsNilpotent G] (W : P.Witness G)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) {u : ℕ} (hu : 2 ≤ u) (j : Fin (P.layout.layerSize (u + 1))) :
    P.radixExponent (u + 1) j = 1 := by
  classical
  obtain ⟨e, _⟩ := W.exists_binaryLayerCoordinates 0 h₁
  have hgen := (W.chart.actual.coreBracket_generates_of_secondMarks P.sites.mark P.sites.weight_mark
    P.sites.a P.sites.b (fun i => W.chart.eq_mark_of_bracket_eq_single
      (P.sites.mark.strictMono (P.sites.lt i)) (W.second i))).2 u hu
  have htwo₁ (x : SimsReadAddLayer G 1) : (2 : ℕ) • x = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero]
    ext i
    simp [Pi.smul_apply, nsmul_eq_mul, show (2 : 𝔽₂) = 0 by decide]
  have htwo : (2 : ℕ) • AddMonoidHom.id (SimsReadAddLayer G (u + 1)) = 0 := by
    apply AddMonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨x, y, _, rfl⟩
    change (2 : ℕ) • simsRightHomogeneousBracket G u 1 x y = 0
    rw [← map_nsmul, htwo₁, map_zero]
  let X := W.chart.actual
  let x := simsWeightChartProjectedMarks P.layout X.mark X.mark_weight (u + 1)
  let S := PrimePresentation.generatorPrefix x j.val
  let T := PrimePresentation.generatorPrefix x (j.val + 1)
  have hpow : x j ^ 2 = 1 := DFunLike.congr_fun htwo (Additive.ofMul (x j))
  have hsmall : Nat.card T ≤ 2 * Nat.card S := by
    dsimp only [T]
    rw [PrimePresentation.generatorPrefix_succ x j]
    exact PrimePresentation.card_closure_insert_pow_le (by decide : 0 < 2) S (x j)
      (by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _) (hpow ▸ S.one_mem)
  have hrel := X.layer_relIndex (u + 1) (by omega) j
  change S.relIndex T = 2 ^ X.radixExponent (u + 1) j at hrel
  have hcard := S.relIndex_mul_card T
  have hST : S ≤ T := PrimePresentation.generatorPrefix_mono x (Nat.le_succ _)
  rw [inf_eq_left.mpr hST] at hcard
  have hm : 2 ^ P.radixExponent (u + 1) j ≤ 2 := by
    have h := Nat.le_of_mul_le_mul_right (hcard.le.trans hsmall) (show 0 < Nat.card S from Nat.card_pos)
    simpa only [hrel, X, W.radix] using h
  have hpos : 1 ≤ P.radixExponent (u + 1) j := P.1.one_le_blocksFun _
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hm.trans_eq (Nat.pow_one 2).symm)
  omega

/-- An actual chart with at least two bits in its third ordinary layer gives
a higher-rank coordinate or coordinate pair, or one of the two decomposable-table branches. -/
theorem exists_mixedJacobiProjection_or_decomposable [Group.IsNilpotent G] (W : P.Witness G)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.height 3) :
    ∃ (D : W.BinaryLeadingData) (J : ∀ i, W.BinaryScalarJacobiData D i),
      (∃ ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3), IsSingleOrPairMixedProjection P ℓ ∧
        2 ≤ Module.finrank 𝔽₂ ((mixedJacobiAction J).compr₂ ℓ).range) ∨
      HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (P.height 3) ∨
      (P.height 3 = 2 ∧ HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable 1) := by
  classical
  have h₃ : ∀ j, P.radixExponent 3 j = 1 := W.higher_radix_one_of_binaryFirst h₁ (le_refl 2)
  have he : P.height 3 = P.layout.layerSize 3 := by
    change (∑ j, P.radixExponent 3 j) = _
    simp [h₃]
  obtain ⟨D⟩ := W.nonempty_binaryLeadingData h₁ h₂
  let J (i) := Classical.choice (W.nonempty_binaryScalarJacobiData D h₃ i)
  refine ⟨D, J, ?_⟩
  by_cases high : ∃ ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3), IsSingleOrPairMixedProjection P ℓ ∧
      2 ≤ Module.finrank 𝔽₂ ((mixedJacobiAction J).compr₂ ℓ).range
  · exact Or.inl high
  right
  push Not at high
  obtain ⟨h, hp⟩ := mixed_scalar_le_one J fun ℓ hℓ => by have := high ℓ hℓ; omega
  rcases decomposable_or_two_of_rankOneMixed J (by omega) h hp with ⟨_, hfull⟩ | ⟨_, htwo, hone⟩
  · exact Or.inl (he.symm ▸ hfull)
  · exact Or.inr ⟨by omega, hone⟩

end SimsOuterProfile.Witness

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.exists_mixedJacobiProjection_or_decomposable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.exists_mixedJacobiProjection_or_decomposable

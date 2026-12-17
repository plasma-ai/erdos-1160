module

public import Erdos1160.Classes
public import Erdos1160.HigmanGroup
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.Order.Sym2

/-!
# Higman's lower count

Let `D = d(d+1)/2`. Among the `2^(kD)` families `b`, those that do not span `W` lie in
the kernel of a nonzero functional, so there are at most `2^k * 2^((k-1)D)` of them.
Each isomorphism class of order `2^(d+k)` contains at most `|GL(d, 𝔽₂)| * |GL(k, 𝔽₂)|` of
the groups `HG b` with spanning `b`, since an additive bijection of `𝔽₂^n` sends the unit
vectors to a basis. Hence

`2^(kD) ≤ |GL(d, 𝔽₂)| * |GL(k, 𝔽₂)| * g(2^(d+k)) + 2^k * 2^((k-1)D)`,

and `|GL(n, 𝔽₂)| ≤ 2^(n²)` gives the cruder form used for the general bound.
-/

@[expose] public section

open Finset

namespace Erdos1160

namespace Higman

/-- There are `d(d+1)/2` pairs `i ≤ j` in `Fin d`. -/
theorem card_idx (d : ℕ) : Fintype.card (Idx d) = d * (d + 1) / 2 := by
  rw [← Fintype.card_congr Sym2.sortEquiv, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

/-- The additive bijections of `𝔽₂^n` form a finite set. -/
theorem finite_addAut (n : ℕ) : Finite ((Fin n → ZMod 2) ≃+ (Fin n → ZMod 2)) :=
  Finite.of_injective (fun e : (Fin n → ZMod 2) ≃+ (Fin n → ZMod 2) => (e : _ → _))
    DFunLike.coe_injective

/-- The order `∏_{i<n} (2^n - 2^i)` of `GL(n, 𝔽₂)`. -/
def glCard (n : ℕ) : ℕ := ∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ))

/-- An additive bijection of `𝔽₂^n` sends the unit vectors to a basis, so there are at most
`|GL(n, 𝔽₂)|` of them. -/
theorem card_addAut_le_glCard (n : ℕ) :
    Nat.card ((Fin n → ZMod 2) ≃+ (Fin n → ZMod 2)) ≤ glCard n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F : ((Fin n → ZMod 2) ≃+ (Fin n → ZMod 2)) →
      {s : Fin n → Fin n → ZMod 2 // LinearIndependent (ZMod 2) s} := fun e =>
    ⟨fun i => e (Pi.single i 1), by
      have hli := (Pi.basisFun (ZMod 2) (Fin n)).linearIndependent.map'
        (e.toAddMonoidHom.toZModLinearMap 2) (LinearMap.ker_eq_bot.2 e.injective)
      convert hli using 1
      funext i
      simp⟩
  have hinj : Function.Injective F := by
    intro e e' h
    have h' : ∀ i, e (Pi.single i 1) = e' (Pi.single i 1) := fun i =>
      congrFun (congrArg Subtype.val h) i
    have hhom : e.toAddMonoidHom = e'.toAddMonoidHom := by
      refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
      rcases zmod_two_cases x with rfl | rfl
      · simp
      · exact h' i
    ext v i
    exact congrFun (DFunLike.congr_fun hhom v) i
  have := finite_addAut n
  calc Nat.card ((Fin n → ZMod 2) ≃+ (Fin n → ZMod 2))
      ≤ Nat.card {s : Fin n → Fin n → ZMod 2 // LinearIndependent (ZMod 2) s} :=
        Nat.card_le_card_of_injective _ hinj
    _ = glCard n := by
        rw [card_linearIndependent (by simp)]
        simp [glCard]

/-- `|GL(n, 𝔽₂)| ≤ 2^(n²)`. -/
theorem glCard_le (n : ℕ) : glCard n ≤ 2 ^ (n * n) := by
  calc glCard n ≤ ∏ _i : Fin n, 2 ^ n := Finset.prod_le_prod fun i _ => Nat.sub_le _ _
    _ = 2 ^ (n * n) := by simp [← pow_mul]

variable (d k : ℕ)

/-- The isomorphism class of `HG b`. -/
noncomputable def hclass (b : Idx d → Fin k → ZMod 2) :
    Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
  cls (FiniteGrp.of (HG b))

open Classical in
/-- The spanning families. -/
noncomputable def spanning : Finset (Idx d → Fin k → ZMod 2) :=
  univ.filter Spans

open Classical in
/-- Each class contains at most `|GL(d, 𝔽₂)| * |GL(k, 𝔽₂)|` spanning groups `HG b`. -/
theorem card_fiber_le (b : Idx d → Fin k → ZMod 2) (hb : b ∈ spanning d k) :
    #{b' ∈ spanning d k | hclass d k b' = hclass d k b} ≤ glCard d * glCard k := by
  let Aut (n : ℕ) := (Fin n → ZMod 2) ≃+ (Fin n → ZMod 2)
  have : Finite (Aut d) := finite_addAut d
  have : Finite (Aut k) := finite_addAut k
  let _ : Fintype (Aut d × Aut k) := Fintype.ofFinite _
  let F : Aut d × Aut k → (Idx d → Fin k → ZMod 2) :=
    fun AB => decode fun u => AB.2 (quad b (AB.1.symm u))
  have hsub : {b' ∈ spanning d k | hclass d k b' = hclass d k b} ⊆ univ.image F := by
    intro b' hb'
    simp only [spanning, mem_filter, mem_univ, true_and] at hb' hb
    obtain ⟨hs', hcl⟩ := hb'
    obtain ⟨φ⟩ := (cls_eq_iff _ _).1 hcl.symm
    obtain ⟨A, B, hAB⟩ := exists_aut_of_mulEquiv b hb hs' φ
    have hq : quad b' = fun u => B (quad b (A.symm u)) :=
      funext fun u => by rw [hAB, AddEquiv.apply_symm_apply]
    refine mem_image.2 ⟨(A, B), mem_univ _, ?_⟩
    rw [← decode_quad b', hq]
  calc #{b' ∈ spanning d k | hclass d k b' = hclass d k b}
      ≤ #(univ.image F) := card_le_card hsub
    _ ≤ #(univ : Finset (Aut d × Aut k)) := card_image_le
    _ = Nat.card (Aut d) * Nat.card (Aut k) := by
        rw [card_univ, Fintype.card_eq_nat_card, Nat.card_prod]
    _ ≤ glCard d * glCard k := Nat.mul_le_mul (card_addAut_le_glCard d) (card_addAut_le_glCard k)

open Classical in
/-- The spanning families number at most `|GL(d, 𝔽₂)| * |GL(k, 𝔽₂)| * g(2^(d+k))`. -/
theorem card_spanning_le : #(spanning d k) ≤ glCard d * glCard k * g (2 ^ (d + k)) := by
  refine (card_le_mul_card_image (f := hclass d k) _ _ fun a ha => ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    exact card_fiber_le d k b hb
  · rw [g, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (classes_finite _)
    intro x hx
    obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact ⟨FiniteGrp.of (HG b), card_HG b, rfl⟩

/-- A nonzero functional on `𝔽₂^k` has a kernel of order `2^(k-1)`. -/
theorem card_ker (f : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) :
    Nat.card (LinearMap.ker f) * 2 = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hW : Nat.card (Fin k → ZMod 2) = 2 ^ k := by simp
  have hrange : LinearMap.range f = ⊤ := Module.Dual.range_eq_top_of_ne_zero (f := f) hf
  have hq : Nat.card ((Fin k → ZMod 2) ⧸ LinearMap.ker f) = 2 := by
    rw [Nat.card_congr (f.quotKerEquivRange).toEquiv, hrange]
    simp
  rw [← hW, Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f), hq]

/-- The families that do not span number at most `2^k * 2^((k-1)D)`. -/
theorem card_not_spanning_le :
    #(univ \ spanning d k) ≤ 2 ^ k * 2 ^ ((k - 1) * Fintype.card (Idx d)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Dual := (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2
  have hDinj : Function.Injective (fun f : Dual => fun i : Fin k => f (Pi.single i 1)) := by
    intro f f' h
    refine LinearMap.pi_ext fun i x => ?_
    rcases zmod_two_cases x with rfl | rfl
    · simp
    · exact congrFun h i
  have : Finite Dual := Finite.of_injective _ hDinj
  let _ : Fintype Dual := Fintype.ofFinite _
  have hcardD : Fintype.card Dual ≤ 2 ^ k := by
    rw [Fintype.card_eq_nat_card]
    calc Nat.card Dual ≤ Nat.card (Fin k → ZMod 2) := Nat.card_le_card_of_injective _ hDinj
      _ = 2 ^ k := by simp
  let bad (f : Dual) : Finset (Idx d → Fin k → ZMod 2) := univ.filter fun b => ∀ p, f (b p) = 0
  have hsub : univ \ spanning d k ⊆ (univ.filter (· ≠ (0 : Dual))).biUnion bad := by
    intro b hb
    simp only [spanning, Spans, mem_sdiff, mem_univ, mem_filter, true_and] at hb
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top (K := ZMod 2)
      (V := Fin k → ZMod 2) _ (lt_top_iff_ne_top.2 hb)
    refine mem_biUnion.2 ⟨f, by simpa using hf0, mem_filter.2 ⟨mem_univ _, fun p => ?_⟩⟩
    exact hle (Submodule.subset_span ⟨p, rfl⟩)
  have hbad (f : Dual) (hf : f ≠ 0) :
      #(bad f) = (2 ^ (k - 1)) ^ Fintype.card (Idx d) := by
    have hker := card_ker k f hf
    have hk : Nat.card (LinearMap.ker f) = 2 ^ (k - 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hker
      · rw [← Nat.pow_sub_mul_pow 2 (by omega : 1 ≤ k), pow_one] at hker
        exact Nat.eq_of_mul_eq_mul_right (by norm_num) hker
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypePiEquivPi
      (β := fun _ : Idx d => Fin k → ZMod 2) (p := fun _ w => f w = 0)), Fintype.card_pi]
    simp only [prod_const, card_univ]
    congr 1
    rw [← hk, Fintype.card_eq_nat_card]
    rfl
  calc #(univ \ spanning d k)
      ≤ #((univ.filter (· ≠ (0 : Dual))).biUnion bad) := card_le_card hsub
    _ ≤ ∑ f ∈ univ.filter (· ≠ (0 : Dual)), #(bad f) := card_biUnion_le
    _ = ∑ _f ∈ univ.filter (· ≠ (0 : Dual)), (2 ^ (k - 1)) ^ Fintype.card (Idx d) :=
        sum_congr rfl fun f hf => hbad f (mem_filter.1 hf).2
    _ ≤ Fintype.card Dual * (2 ^ (k - 1)) ^ Fintype.card (Idx d) := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_filter_le _ _)
    _ ≤ 2 ^ k * 2 ^ ((k - 1) * Fintype.card (Idx d)) := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_right _ hcardD

/-- **Higman's count.** With `D = d(d+1)/2`,
`2^(kD) ≤ |GL(d, 𝔽₂)| * |GL(k, 𝔽₂)| * g(2^(d+k)) + 2^k * 2^((k-1)D)`. -/
theorem higman_count_exact :
    2 ^ (k * (d * (d + 1) / 2)) ≤
      glCard d * glCard k * g (2 ^ (d + k)) + 2 ^ k * 2 ^ ((k - 1) * (d * (d + 1) / 2)) := by
  classical
  rw [← card_idx]
  have htotal : #(univ : Finset (Idx d → Fin k → ZMod 2)) = 2 ^ (k * Fintype.card (Idx d)) := by
    rw [card_univ, Fintype.card_pi]
    simp [prod_const, ← pow_mul]
  have hsplit := card_sdiff_add_card_eq_card (subset_univ (spanning d k))
  rw [← htotal, ← hsplit, add_comm]
  exact Nat.add_le_add (card_spanning_le d k) (card_not_spanning_le d k)

/-- **Higman's count** with `2^(n²)` in place of `|GL(n, 𝔽₂)|`. -/
theorem higman_count :
    2 ^ (k * (d * (d + 1) / 2)) ≤
      2 ^ (d * d) * 2 ^ (k * k) * g (2 ^ (d + k)) + 2 ^ k * 2 ^ ((k - 1) * (d * (d + 1) / 2)) :=
  (higman_count_exact d k).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (glCard_le d) (glCard_le k))) _)

end Higman

end Erdos1160

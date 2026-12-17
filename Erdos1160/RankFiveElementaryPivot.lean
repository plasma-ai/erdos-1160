module

public import Erdos1160.FrattiniKernelSquareSubgroupAction
public import Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.CommonFixedFrattiniChart
import Erdos1160.RankFiveMixedThirtyTwoAction
import Mathlib.Tactic.Group

/-!
# A rank-two conjugation pivot in an elementary kernel of order 32
-/

@[expose] public section

open GroupExtension

namespace Erdos1160

/-- Coordinates for the elementary kernel with two Jordan blocks of length two. -/
abbrev RankFivePivotKernel := Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2)

private abbrev N := RankFivePivotKernel
private abbrev Q := Multiplicative (Fin 5 → ZMod 2)

private instance : Fintype N := inferInstanceAs (Fintype ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2))
private instance : DecidableEq N := inferInstanceAs (DecidableEq ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2))

/-- The pivot exchanges the two coordinate planes. -/
def rankFivePivot (a : RankFivePivotKernel) : RankFivePivotKernel := Multiplicative.ofAdd (a.toAdd.2.1, a.toAdd.1, a.toAdd.2.2)

private def seed (a : N) := a.toAdd.2.2
private def tail (a : N) := (a.toAdd.1, seed a)
private abbrev trimmed (a : N) := a.toAdd.1 = 0

private theorem inv_self : ∀ a : N, a⁻¹ = a := by decide +kernel

private theorem trim_exists : ∀ a : N, ∃ c : N, trimmed (c * (rankFivePivot c)⁻¹ * a) := by
  decide +kernel

private theorem recover_seed : ∀ a b : N, trimmed a → trimmed b → seed a = seed b →
    a * rankFivePivot a = b * rankFivePivot b → a = b := by decide +kernel

private theorem recover_tail : ∀ a b : N, tail a = tail b →
    a * rankFivePivot a = b * rankFivePivot b → a = b := by decide +kernel

private theorem move {E T : Type*} [Group E] [Group T] {K : Type*} [CommGroup K]
    (S : GroupExtension K E T) (x : E) (u : K) :
    x * S.inl u = S.inl (S.conjAct x u) * x := by
  rw [S.inl_conjAct_comm]
  group

/-- Conjugating a swap by a third lift determines the deviation of its coefficient. -/
theorem pivot_swap_deviation {K E T : Type*} [CommGroup K] [Group E] [Group T]
    (S : GroupExtension K E T) (x y z : E) (u v b : K)
    (hu : y * x = S.inl u * (x * y)) (hv : z * x = S.inl v * (x * z))
    (hb : z * y = S.inl b * (y * z)) :
    b / S.conjAct x b = (v * S.conjAct z u) / (u * S.conjAct y v) := by
  have h₁ : z * (y * x) = S.inl (S.conjAct z u * v * S.conjAct x b) * (x * (y * z)) := by
    calc
      _ = (z * S.inl u) * (x * y) := by rw [hu, mul_assoc]
      _ = S.inl (S.conjAct z u) * ((z * x) * y) := by rw [move S]; group
      _ = (S.inl (S.conjAct z u) * S.inl v) * (x * (z * y)) := by rw [hv]; group
      _ = (S.inl (S.conjAct z u) * S.inl v) * ((x * S.inl b) * (y * z)) := by rw [hb, mul_assoc x]
      _ = _ := by rw [move S x b]; simp only [map_mul]; group
  have h₂ : (z * y) * x = S.inl (b * S.conjAct y v * u) * (x * (y * z)) := by
    calc
      _ = S.inl b * (y * (z * x)) := by rw [hb]; group
      _ = S.inl b * ((y * S.inl v) * (x * z)) := by rw [hv, mul_assoc y]
      _ = (S.inl b * S.inl (S.conjAct y v)) * ((y * x) * z) := by rw [move S]; group
      _ = _ := by rw [hu]; simp only [map_mul]; group
  have h := S.inl_injective (mul_right_cancel (h₁.symm.trans ((mul_assoc z y x).symm.trans h₂)))
  apply div_eq_div_iff_mul_eq_mul.mpr
  calc
    _ = b * S.conjAct y v * u := by ac_rfl
    _ = _ := by rw [← h]; ac_rfl

/-- Fixed ordered conjugation actions on five quotient lifts. -/
def RankFiveElementaryPivotChart (α : Fin 5 → MulAut RankFivePivotKernel) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension RankFivePivotKernel P (Multiplicative (Fin 5 → ZMod 2))) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧ ∀ i, S.conjAct (x i) = α i

private theorem square_exists {E : Type*} [Group E] (S : GroupExtension N E Q) (x : E) :
    ∃ a : N, x ^ 2 = S.inl a := by
  have h : x ^ 2 ∈ S.rightHom.ker := MonoidHom.mem_ker.mpr
    ((map_pow _ _ _).trans (rankFiveMixedBinaryQuotient_square (S.rightHom x)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ h)
  exact ⟨a, ha.symm⟩

private theorem normalized {α : Fin 5 → MulAut N} (hα : ∀ a, α 0 a = rankFivePivot a)
    {P : FiniteGrp.{0}} (h : RankFiveElementaryPivotChart α P) :
    ∃ (S : GroupExtension N P Q) (y : Fin 5 → P) (a : Fin 5 → N) (b : Fin 5 → Fin 5 → N),
      Function.Bijective (elementaryExtensionWord S y) ∧ (∀ i, S.conjAct (y i) = α i) ∧
      (∀ i, y i ^ 2 = S.inl (a i)) ∧ (∀ i j, y j * y i = S.inl (b i j) * (y i * y j)) ∧
      trimmed (a 0) ∧ ∀ j, j ≠ 0 → trimmed (b 0 j) := by
  classical
  obtain ⟨S, x, hbij, hx⟩ := h
  obtain ⟨a₀, ha₀⟩ := square_exists S (x 0)
  obtain ⟨c₀, hc₀⟩ := trim_exists a₀
  let X := S.inl c₀ * x 0
  have hX : S.conjAct X = α 0 := by
    simpa [X, S.conjAct_eq_quotientActionOfCommKernel_comp, S.rightHom_inl] using hx 0
  have hpow : X ^ 2 = S.inl (c₀ * (rankFivePivot c₀)⁻¹ * a₀) := by
    change (S.inl c₀ * x 0) ^ 2 = _
    rw [inv_self, ← hα, ← hx]
    calc
      _ = S.inl c₀ * ((x 0 * S.inl c₀) * x 0) := by rw [pow_two]; group
      _ = (S.inl c₀ * S.inl (S.conjAct (x 0) c₀)) * (x 0 ^ 2) := by rw [move S, pow_two]; group
      _ = _ := by rw [ha₀, map_mul, map_mul]
  choose v hv using fun j => chart_swap S X (x j)
  choose c hc using fun j => trim_exists (v j)
  let y (j : Fin 5) := if j = 0 then X else S.inl (c j) * x j
  have hzero : y 0 = X := by simp [y]
  have hqy (j : Fin 5) : S.rightHom (y j) = S.rightHom (x j) := by
    by_cases hj : j = 0 <;> simp [y, X, hj, S.rightHom_inl]
  have hy (j : Fin 5) : S.conjAct (y j) = α j := by
    rw [← hx, S.conjAct_eq_quotientActionOfCommKernel_comp]
    exact congrArg S.quotientActionOfCommKernel (hqy j)
  choose a ha using fun i => square_exists S (y i)
  choose b hb using fun i j => chart_swap S (y i) (y j)
  refine ⟨S, y, a, b, elementaryExtensionWord_bijective_congr S x y hqy hbij, hy, ha, hb, ?_, ?_⟩
  · have he := S.inl_injective ((ha 0).symm.trans (hzero ▸ hpow))
    rwa [he]
  · intro j hj
    have hs := change_activeSwap S X (x j) _ hX (v j) (c j) (hv j)
    have hh := hb 0 j
    simp only [hzero, y, ite_eq_right hj] at hh
    rw [hα] at hs
    have he := S.inl_injective (mul_right_cancel (hh.symm.trans hs))
    rw [he]
    exact hc j

private abbrev Tail := (ZMod 2 × ZMod 2) × ZMod 2
private abbrev Code := ZMod 2 × (Fin 4 → ZMod 2 × Tail) × (ElementarySwapPosition (Fin 4) → Tail)

private theorem card_code : Nat.card Code = 2 ^ 35 := by
  have h : Fintype.card (ElementarySwapPosition (Fin 4)) = 6 := by decide +kernel
  simp [Code, Tail, Nat.card_eq_fintype_card, Fintype.card_prod, h]

/-- A fixed action chart with a pivot of rank two has at most 35 free binary coefficients. -/
theorem gWith_rankFiveElementaryPivotChart_le (α : Fin 5 → MulAut RankFivePivotKernel)
    (hα : ∀ a, α 0 a = rankFivePivot a) (n : ℕ) :
    gWith (RankFiveElementaryPivotChart α) n ≤ 2 ^ 35 := by
  classical
  let C := classesWith (RankFiveElementaryPivotChart α) n
  let : Finite C := (classesWith_finite _ _).to_subtype
  have hrep (c : C) : ∃ P : FiniteGrp.{0}, RankFiveElementaryPivotChart α P ∧ cls P = c.val := by
    obtain ⟨P, ⟨_, h⟩, he⟩ := c.property
    exact ⟨P, h, he⟩
  choose P hp hcls using hrep
  choose S x a b hbij hact hsq hswap haTrim hbTrim using fun c => normalized hα (hp c)
  let code (c : C) : Code := (seed (a c 0), fun j => (seed (b c 0 j.succ), tail (a c j.succ)),
    fun p => tail (b c p.val.1.succ p.val.2.succ))
  have hfix (c : C) : a c 0 * rankFivePivot (a c 0) = 1 := by
    have h := fixed_square_of_active_lift (S c) (x c 0) (a c 0) (hsq c 0)
    rw [hact, hα] at h
    rw [h]
    exact (congrArg (fun z : N => z * a c 0) (inv_self (a c 0)).symm).trans (inv_mul_cancel _)
  have hswapnorm (c : C) (j : Fin 5) :
      b c 0 j * rankFivePivot (b c 0 j) * a c 0 = α j (a c 0) := by
    have h := frattini_extension_swap_norm (S c) (x c 0) (x c j) _ _ (hsq c 0) (hswap c 0 j)
    simpa only [hact, hα] using h.symm
  have hsqnorm (c : C) (j : Fin 5) :
      a c j * rankFivePivot (a c j) = b c 0 j * α j (b c 0 j) := by
    have hs : x c 0 * x c j = (S c).inl ((b c 0 j)⁻¹) * (x c j * x c 0) := by
      rw [hswap c 0 j, map_inv, inv_mul_cancel_left]
    have h := frattini_extension_swap_norm (S c) (x c j) (x c 0) _ _ (hsq c j) hs
    rw [hact, hact, hα, inv_self] at h
    rw [h, mul_comm _ (a c j), ← mul_assoc, ← inv_self (a c j)]
    simp only [inv_self, ← pow_two]
    have hh : ∀ z : N, z ^ 2 = 1 := by decide +kernel
    rw [hh, one_mul]
  have htrip (c : C) (i j : Fin 5) : b c i j * rankFivePivot (b c i j) =
      (b c 0 j * α j (b c 0 i)) / (b c 0 i * α i (b c 0 j)) := by
    have h := pivot_swap_deviation (S c) (x c 0) (x c i) (x c j) _ _ _
      (hswap c 0 i) (hswap c 0 j) (hswap c i j)
    rw [hact, hact, hact, hα, div_eq_mul_inv, inv_self] at h
    exact h
  have hinj : Function.Injective code := by
    intro c d he
    have hzero : a c 0 = a d 0 := recover_seed _ _ (haTrim c) (haTrim d)
      (congrArg Prod.fst he) ((hfix c).trans (hfix d).symm)
    have hb (j : Fin 4) : b c 0 j.succ = b d 0 j.succ := by
      apply recover_seed _ _ (hbTrim c _ j.succ_ne_zero) (hbTrim d _ j.succ_ne_zero)
        (congrArg (fun z : Code => (z.2.1 j).1) he)
      apply mul_right_cancel (b := a d 0)
      rw [← hzero, hswapnorm, hzero, hswapnorm]
    have ha (i : Fin 5) : a c i = a d i := by
      refine Fin.cases hzero (fun j => ?_) i
      apply recover_tail _ _ (congrArg (fun z : Code => (z.2.1 j).2) he)
      rw [hsqnorm, hsqnorm, hb]
    have hb' (i j : Fin 5) (hij : i < j) : b c i j = b d i j := by
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · exact fun _ => hb j
      · simp
      · intro hij
        let p : ElementarySwapPosition (Fin 4) := ⟨(i,j), Fin.succ_lt_succ_iff.mp hij⟩
        apply recover_tail _ _ (congrArg (fun z : Code => z.2.2 p) he)
        rw [htrip, htrip, hb, hb]
    have hi := mulEquiv_of_same_elementary_lifts (S c) (S d) (x c) (x d)
      (fun i => (hact c i).trans (hact d i).symm)
      (fun i => ⟨_, hsq c i, (ha i).symm ▸ hsq d i⟩)
      (fun i j hij => ⟨_, hswap c i j, (hb' i j hij).symm ▸ hswap d i j⟩) (hbij c) (hbij d)
    exact Subtype.ext ((hcls c).symm.trans (((cls_eq_iff _ _).2 hi).trans (hcls d)))
  exact (Nat.card_coe_set_eq C).symm.trans_le
    ((Nat.card_le_card_of_injective code hinj).trans_eq card_code)

end Erdos1160

/-- info: 'Erdos1160.gWith_rankFiveElementaryPivotChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rankFiveElementaryPivotChart_le

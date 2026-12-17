module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Abel

/-!
# Higman's groups of class at most two

Let `V = 𝔽₂^d` and `W = 𝔽₂^k`. Each family `b` of vectors of `W` indexed by the
pairs `i ≤ j` in `Fin d` gives a bilinear map `β(v, v') = ∑ v_i v'_j b_{ij}` and a
group `HG b` on `V × W` with product `(v, w)(v', w') = (v + v', w + w' + β(v, v'))`.
The square of `(v, 0)` is `(0, q(v))` with `q(v) = β(v, v)`.

When the vectors `b_{ij}` span `W`, the elements with first coordinate zero are
exactly the products of squares. An isomorphism `HG b ≃* HG b'` between two such
groups therefore preserves these elements, and it induces additive bijections
`A` of `V` and `B` of `W` with `B (q_b v) = q_{b'} (A v)`. The quadratic map `q_b`
determines `b`, so each isomorphism class contains at most `|Aut V| |Aut W|` of
these groups.
-/

@[expose] public section

open Finset

namespace Erdos1160

namespace Higman

variable {d k : ℕ}

/-- The pairs `i ≤ j` in `Fin d`. -/
abbrev Idx (d : ℕ) : Type := {p : Fin d × Fin d // p.1 ≤ p.2}

/-- The bilinear map `β(v, v') = ∑_{i ≤ j} v_i v'_j b_{ij}`. -/
def beta (b : Idx d → Fin k → ZMod 2) (v v' : Fin d → ZMod 2) : Fin k → ZMod 2 :=
  fun l => ∑ p : Idx d, v p.1.1 * v' p.1.2 * b p l

/-- The quadratic map `q(v) = β(v, v)`. -/
def quad (b : Idx d → Fin k → ZMod 2) (v : Fin d → ZMod 2) : Fin k → ZMod 2 :=
  beta b v v

variable (b : Idx d → Fin k → ZMod 2)

theorem beta_add_left (v v' v'' : Fin d → ZMod 2) :
    beta b (v + v') v'' = beta b v v'' + beta b v' v'' := by
  ext l
  simp only [beta, Pi.add_apply, add_mul, sum_add_distrib]

theorem beta_add_right (v v' v'' : Fin d → ZMod 2) :
    beta b v (v' + v'') = beta b v v' + beta b v v'' := by
  ext l
  simp only [beta, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

theorem beta_neg_left (v v' : Fin d → ZMod 2) : beta b (-v) v' = -beta b v v' := by
  ext l
  simp only [beta, Pi.neg_apply, neg_mul, sum_neg_distrib]

theorem beta_zero_left (v : Fin d → ZMod 2) : beta b 0 v = 0 := by
  ext l
  simp [beta]

theorem beta_zero_right (v : Fin d → ZMod 2) : beta b v 0 = 0 := by
  ext l
  simp [beta]

/-- `β(e_i, e_j)` is `b_{ij}` when `i ≤ j` and zero otherwise. -/
theorem beta_single (i j : Fin d) :
    beta b (Pi.single i 1) (Pi.single j 1) = if h : i ≤ j then b ⟨(i, j), h⟩ else 0 := by
  ext l
  simp only [beta]
  split_ifs with h
  · rw [sum_eq_single ⟨(i, j), h⟩]
    · simp
    · rintro ⟨⟨a, c⟩, hac⟩ - hne
      by_cases ha : a = i
      · subst ha
        have hc : c ≠ j := fun hc => hne (by subst hc; rfl)
        simp [hc]
      · simp [Pi.single_apply, ha]
    · simp
  · refine sum_eq_zero fun p _ => ?_
    by_cases ha : p.1.1 = i
    · have hc : p.1.2 ≠ j := fun hc => h (ha ▸ hc ▸ p.2)
      simp [Pi.single_apply, hc]
    · simp [Pi.single_apply, ha]

/-- `q(v + v') = q(v) + q(v') + β(v, v') + β(v', v)`. -/
theorem quad_add (v v' : Fin d → ZMod 2) :
    quad b (v + v') = quad b v + quad b v' + beta b v v' + beta b v' v := by
  simp only [quad, beta_add_left, beta_add_right]
  abel

/-- Recover a family from a map `V → W`, inverting `quad`. -/
def decode (f : (Fin d → ZMod 2) → Fin k → ZMod 2) (p : Idx d) : Fin k → ZMod 2 :=
  if p.1.1 = p.1.2 then f (Pi.single p.1.1 1)
  else f (Pi.single p.1.1 1 + Pi.single p.1.2 1) - f (Pi.single p.1.1 1) - f (Pi.single p.1.2 1)

theorem decode_quad : decode (quad b) = b := by
  funext ⟨⟨i, j⟩, hij⟩
  simp only [decode]
  split_ifs with h
  · have h' : i = j := h
    subst h'
    simp [quad, beta_single]
  · have hji : ¬ j ≤ i := fun hji => h (le_antisymm hij hji)
    rw [quad_add, beta_single, beta_single]
    simp only [hij, hji, dite_true, dite_false]
    abel

/-- The group `HG b`, with underlying set `V × W`. -/
@[ext]
structure HG (b : Idx d → Fin k → ZMod 2) where
  /-- The coordinate in `V`. -/
  v : Fin d → ZMod 2
  /-- The coordinate in `W`. -/
  w : Fin k → ZMod 2

instance : Mul (HG b) := ⟨fun x y => ⟨x.v + y.v, x.w + y.w + beta b x.v y.v⟩⟩

instance : One (HG b) := ⟨⟨0, 0⟩⟩

instance : Inv (HG b) := ⟨fun x => ⟨-x.v, -x.w + beta b x.v x.v⟩⟩

theorem mul_def (x y : HG b) : x * y = ⟨x.v + y.v, x.w + y.w + beta b x.v y.v⟩ := rfl

theorem one_def : (1 : HG b) = ⟨0, 0⟩ := rfl

instance : Group (HG b) :=
  Group.ofLeftAxioms
    (fun x y z => by
      simp only [mul_def, HG.mk.injEq, beta_add_left, beta_add_right]
      constructor <;> abel)
    (fun x => by simp [mul_def, one_def, beta_zero_left])
    (fun x => by
      show (⟨-x.v + x.v, -x.w + beta b x.v x.v + x.w + beta b (-x.v) x.v⟩ : HG b) = ⟨0, 0⟩
      rw [beta_neg_left]
      ext <;> simp <;> simp only [CharTwo.add_self_eq_zero])

/-- `HG b` is in bijection with `V × W`. -/
def equivProd : HG b ≃ (Fin d → ZMod 2) × (Fin k → ZMod 2) where
  toFun x := (x.v, x.w)
  invFun p := ⟨p.1, p.2⟩

instance : Finite (HG b) := Finite.of_equiv _ (equivProd b).symm

theorem card_HG : Nat.card (HG b) = 2 ^ (d + k) := by
  rw [Nat.card_congr (equivProd b), Nat.card_prod, Nat.card_pi, Nat.card_pi]
  simp [pow_add]

theorem sq_mk (v : Fin d → ZMod 2) : (⟨v, 0⟩ : HG b) ^ 2 = ⟨0, quad b v⟩ := by
  rw [pow_two]
  show (⟨v + v, 0 + 0 + beta b v v⟩ : HG b) = _
  ext i
  · simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero (v i)
  · simp [quad]

theorem mk_zero_mul (w w' : Fin k → ZMod 2) :
    (⟨0, w⟩ : HG b) * ⟨0, w'⟩ = ⟨0, w + w'⟩ := by
  simp [mul_def, beta_zero_left]

theorem mk_mul_mk_zero (v : Fin d → ZMod 2) (w : Fin k → ZMod 2) :
    (⟨v, 0⟩ : HG b) * ⟨0, w⟩ = ⟨v, w⟩ := by
  simp [mul_def, beta_zero_right]

theorem mk_v_mul (v v' : Fin d → ZMod 2) :
    (⟨v, 0⟩ : HG b) * ⟨v', 0⟩ = (⟨v + v', 0⟩ : HG b) * ⟨0, beta b v v'⟩ := by
  simp [mul_def, beta_zero_right]

/-- The first coordinate of a square is zero. -/
theorem sq_v (x : HG b) : (x ^ 2).v = 0 := by
  rw [pow_two]
  show x.v + x.v = 0
  ext i
  exact CharTwo.add_self_eq_zero (x.v i)

theorem mul_v (x y : HG b) : (x * y).v = x.v + y.v := rfl

theorem mul_w (x y : HG b) : (x * y).w = x.w + y.w + beta b x.v y.v := rfl

/-- The second coordinate of a square is the value of `q` at the first. -/
theorem sq_w (x : HG b) : (x ^ 2).w = quad b x.v := by
  rw [pow_two, mul_w]
  ext i
  simp only [Pi.add_apply, CharTwo.add_self_eq_zero, zero_add, quad]

/-- The vectors `b_{ij}` lie in the span of the values of `q`. -/
theorem b_mem_span (p : Idx d) : b p ∈ Submodule.span (ZMod 2) (Set.range (quad b)) := by
  rw [← congrFun (decode_quad b) p, decode]
  split_ifs
  · exact Submodule.subset_span ⟨_, rfl⟩
  · exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.subset_span ⟨_, rfl⟩)

/-- The span condition: the vectors `b_{ij}` span `W`. -/
def Spans (b : Idx d → Fin k → ZMod 2) : Prop :=
  Submodule.span (ZMod 2) (Set.range b) = ⊤

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- If `b` spans, a homomorphism from `HG b` maps elements with first coordinate zero to
elements with first coordinate zero, since they are products of squares. -/
theorem map_v_eq_zero {b' : Idx d → Fin k → ZMod 2} (hb : Spans b) (φ : HG b →* HG b')
    (w : Fin k → ZMod 2) : (φ ⟨0, w⟩).v = 0 := by
  have hw : w ∈ Submodule.span (ZMod 2) (Set.range (quad b)) := by
    have hle : Submodule.span (ZMod 2) (Set.range b) ≤
        Submodule.span (ZMod 2) (Set.range (quad b)) :=
      Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact b_mem_span b p)
    exact hle (hb ▸ Submodule.mem_top)
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [← sq_mk, map_pow]
    exact sq_v b' _
  | zero =>
    have : (⟨0, 0⟩ : HG b) = 1 := rfl
    rw [this, map_one]
    rfl
  | add x y _ _ hx hy =>
    rw [← mk_zero_mul, map_mul, mul_v, hx, hy, add_zero]
  | smul a x _ hx =>
    rcases zmod_two_cases a with rfl | rfl
    · have : (⟨0, (0 : ZMod 2) • x⟩ : HG b) = 1 := by ext <;> simp [one_def]
      rw [this, map_one]
      rfl
    · rwa [one_smul]

/-- An isomorphism between two spanning groups induces additive bijections `A` of `V` and
`B` of `W` with `B (q_b v) = q_{b'} (A v)`. -/
theorem exists_aut_of_mulEquiv {b' : Idx d → Fin k → ZMod 2} (hb : Spans b) (hb' : Spans b')
    (φ : HG b ≃* HG b') :
    ∃ (A : (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)) (B : (Fin k → ZMod 2) ≃+ (Fin k → ZMod 2)),
      ∀ v, B (quad b v) = quad b' (A v) := by
  have hz : ∀ w, (φ ⟨0, w⟩).v = 0 := map_v_eq_zero b hb φ.toMonoidHom
  have hz' : ∀ w, (φ.symm ⟨0, w⟩).v = 0 := map_v_eq_zero b' hb' φ.symm.toMonoidHom
  let A : (Fin d → ZMod 2) →+ (Fin d → ZMod 2) :=
    AddMonoidHom.mk' (fun v => (φ ⟨v, 0⟩).v) fun v v' => by
      have h := congrArg (fun x => (φ x).v) (mk_v_mul b v v')
      simp only [map_mul, mul_v, hz, add_zero] at h
      exact h.symm
  let B : (Fin k → ZMod 2) →+ (Fin k → ZMod 2) :=
    AddMonoidHom.mk' (fun w => (φ ⟨0, w⟩).w) fun w w' => by
      have h := congrArg (fun x => (φ x).w) (mk_zero_mul b w w')
      simp only [map_mul, mul_w, hz, beta_zero_left, add_zero] at h
      exact h.symm
  have hA : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hmk : φ ⟨v, 0⟩ = ⟨0, (φ ⟨v, 0⟩).w⟩ := HG.ext hv rfl
    have := hz' (φ ⟨v, 0⟩).w
    rwa [← hmk, MulEquiv.symm_apply_apply] at this
  have hB : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : φ ⟨0, w⟩ = 1 := HG.ext (hz w) hw
    rw [← map_one φ, φ.injective.eq_iff] at h1
    exact congrArg HG.w h1
  refine ⟨AddEquiv.ofBijective A (Finite.injective_iff_bijective.1 hA),
    AddEquiv.ofBijective B (Finite.injective_iff_bijective.1 hB), fun v => ?_⟩
  show (φ ⟨0, quad b v⟩).w = quad b' (φ ⟨v, 0⟩).v
  rw [← sq_mk, map_pow, sq_w]

end Higman

end Erdos1160

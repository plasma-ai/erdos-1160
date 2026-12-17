module

public import Erdos1160.HigmanSimsVariableWedgeIncidence
public import Erdos1160.HigmanSimsLeadingWedgeRows
import Mathlib.FieldTheory.Finiteness

/-!
# First-table keys for independent scalar outputs expressible as sums of a bounded number of wedges
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Each of the l wedges is specified by its two coordinate covectors. -/
abbrev SimsVariableWedgeKey (d l : ℕ) := Fin l → (Fin d → 𝔽₂) × (Fin d → 𝔽₂)

def simsVariableWedgeRow {d l : ℕ} (key : SimsVariableWedgeKey d l) : SimsLeadingForm d :=
  ∑ j, simsLeadingWedge (key j).1 (key j).2

def HasSimsVariableWedgeLeadingSpan {d r : ℕ} (A : SimsLeadingMatrix d r) (q l : ℕ) : Prop :=
  ∃ k : Fin q → SimsVariableWedgeKey d l, (∀ i, simsVariableWedgeRow (k i) ∈ simsLeadingRowSpan A) ∧
    LinearIndependent 𝔽₂ (fun i => simsVariableWedgeRow (k i))

abbrev SimsVariableWedgeLeadingCode (d r q l : ℕ) :=
  (Fin r → Fin q ⊕ Fin (r-q) → 𝔽₂) × (Fin q → SimsVariableWedgeKey d l) × (Fin (r-q) → SimsLeadingForm d)

def simsVariableWedgeLeadingDecode {d r q l : ℕ} (c : SimsVariableWedgeLeadingCode d r q l) : SimsLeadingMatrix d r :=
  fun i => ∑ j : Fin q ⊕ Fin (r-q), c.1 i j • Sum.elim (fun k => simsVariableWedgeRow (c.2.1 k)) c.2.2 j

theorem exists_simsVariableWedgeLeadingCode {d r q l : ℕ} {A : SimsLeadingMatrix d r}
    (hA : HasSimsVariableWedgeLeadingSpan A q l) :
    q ≤ r ∧ ∃ c : SimsVariableWedgeLeadingCode d r q l, simsVariableWedgeLeadingDecode c = A := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨key, hmem, hind⟩ := hA
  let S := simsLeadingRowSpan A
  let : Module 𝔽₂ S := S.module
  let x (j : Fin q) : S := ⟨simsVariableWedgeRow (key j), hmem j⟩
  have hx : LinearIndependent 𝔽₂ x := hind.codRestrict S hmem
  let J := Module.Basis.sumExtendIndex hx
  let B : Module.Basis (Fin q ⊕ J) 𝔽₂ S := Module.Basis.sumExtend hx
  let : Finite (Fin q ⊕ J) := Module.Finite.finite_basis B
  let : Finite J := Finite.of_injective (Sum.inr : J → Fin q ⊕ J) Sum.inr_injective
  let : Fintype J := Fintype.ofFinite J
  let row (i : Fin r) : S := ⟨A i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hspan : Submodule.span 𝔽₂ (Set.range row) = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp']
    rfl
  have hdim := finrank_le_of_span_eq_top hspan
  have hcard : q + Fintype.card J ≤ r := by
    simpa only [Module.finrank_eq_card_basis B, Fintype.card_sum, Fintype.card_fin] using hdim
  have hqr : q ≤ r := by omega
  let e : J ↪ Fin (r - q) := (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb (by omega))
  let g : Fin q ⊕ J ↪ Fin q ⊕ Fin (r - q) := (Function.Embedding.refl _).sumMap e
  let coeff (i : Fin r) := Function.extend g (B.repr (row i)) (fun _ => 0)
  let extra := Function.extend e (fun j : J => (B (Sum.inr j) : SimsLeadingForm d)) (fun _ => 0)
  refine ⟨hqr, ⟨(coeff, key, extra), ?_⟩⟩
  funext i
  let form := Sum.elim (fun j => simsVariableWedgeRow (key j)) extra
  let term (j : Fin q ⊕ J) := B.repr (row i) j • (B j : SimsLeadingForm d)
  change (∑ k, coeff i k • form k) = A i
  have hf (k : Fin q ⊕ Fin (r - q)) :
      coeff i k • form k = Function.extend g term (fun _ => 0) k := by
    change Function.extend g (B.repr (row i)) (fun _ => 0) k • form k = _
    by_cases hk : k ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hk
      rw [g.injective.extend_apply, g.injective.extend_apply]
      change B.repr (row i) j • form (g j) = B.repr (row i) j • (B j : SimsLeadingForm d)
      congr 1
      cases j with
      | inl j =>
        change simsVariableWedgeRow (key j) = (B (Sum.inl j) : SimsLeadingForm d)
        have hB : B (Sum.inl j) = x j := by
          change Module.Basis.sumExtend hx (Sum.inl j) = x j
          simp [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
          rfl
        rw [hB]
      | inr j =>
        change extra (e j) = (B (Sum.inr j) : SimsLeadingForm d)
        exact e.injective.extend_apply (fun k => (B (Sum.inr k) : SimsLeadingForm d)) (fun _ => 0) j
    · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk, zero_smul]
  calc
    _ = ∑ k, Function.extend g term (fun _ => 0) k :=
      Finset.sum_congr rfl fun k _ => hf k
    _ = ∑ j, term j :=
      Finset.sum_extend_zero_of_injective term g.injective (fun _ => Finset.mem_univ _)
    _ = _ := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply, row, term] using
        congrArg S.subtype (B.sum_repr (row i))

/-- The three code factors spend r squared bits on the row coordinates,
two covectors per wedge for each chosen form, and a strict-pair table for each remaining form. -/
theorem card_simsVariableWedgeLeadingCode {d r q l : ℕ} (hqr : q ≤ r) :
    Nat.card (SimsVariableWedgeLeadingCode d r q l) = 2 ^ (r ^ 2 + 2 * l * d * q + (r - q) * d.choose 2) := by
  classical
  have hp : Nat.card (SimsLeadingPair d) = d.choose 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  simp only [SimsVariableWedgeLeadingCode, SimsVariableWedgeKey, SimsLeadingForm, Nat.card_prod, Nat.card_fun,
    Nat.card_sum, Nat.card_fin, Nat.card_zmod, hp, Nat.add_sub_of_le hqr, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- Count all leading alternating matrices with the specified independent
forms expressible as sums of l wedges in their row span. -/
theorem card_simsVariableWedgeLeadingMatrices_le (d r q l : ℕ) :
    Nat.card {A : SimsLeadingMatrix d r // HasSimsVariableWedgeLeadingSpan A q l} ≤
      2 ^ (r ^ 2 + 2 * l * d * q + (r - q) * d.choose 2) := by
  classical
  let M := {A : SimsLeadingMatrix d r // HasSimsVariableWedgeLeadingSpan A q l}
  by_cases hqr : q ≤ r
  · let decode : SimsVariableWedgeLeadingCode d r q l → SimsLeadingMatrix d r := simsVariableWedgeLeadingDecode
    let embed (A : M) : Set.range decode :=
      ⟨A.val, (exists_simsVariableWedgeLeadingCode A.property).2⟩
    have hinj : Function.Injective embed := by
      intro x y h
      exact Subtype.ext (congrArg (fun y : Set.range decode => y.val) h)
    calc
      Nat.card M ≤ Nat.card (Set.range decode) := Nat.card_le_card_of_injective embed hinj
      _ ≤ Nat.card (SimsVariableWedgeLeadingCode d r q l) := Finite.card_range_le decode
      _ = _ := card_simsVariableWedgeLeadingCode hqr
  · have hempty : IsEmpty M := ⟨fun A => hqr (exists_simsVariableWedgeLeadingCode A.property).1⟩
    change Nat.card M ≤ _
    rw [@Nat.card_of_isEmpty _ hempty]
    exact Nat.zero_le _


variable {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup W] [Module 𝔽₂ W]

theorem hasSimsVariableWedgeLeadingSpan_of_leastCore (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)
    [Finite V] [Finite W] [Module.Finite 𝔽₂ W] {d r s l : ℕ}
    (bV : Module.Basis (Fin d) 𝔽₂ V) (bW : Module.Basis (Fin r) 𝔽₂ W)
    (halt : ∀ x, β x x = 0) (hspan : Submodule.span 𝔽₂ {w | ∃ x y, β x y = w} = ⊤)
    (hmin : ∀ U : Submodule 𝔽₂ V, Submodule.map₂ β U U = ⊤ → s ≤ Module.finrank 𝔽₂ U)
    (hs : 3 ≤ s) (hgap : r + (l + 2).choose 2 + 4 ≤ (l + 1) * (s - 1)) :
    HasSimsVariableWedgeLeadingSpan (simsLeadingTable β bV bW) (s-2) l := by
  classical
  have hr : Module.finrank 𝔽₂ W = r := by simpa using Module.finrank_eq_card_basis bW
  have hcount := card_simsWedgeCovectors_gt β halt hspan hmin (by omega : s-1 < s) (by omega : 2 ≤ s - 1) (hr.symm ▸ hgap)
  let X := simsWedgeCovectors β l
  let U := Submodule.span 𝔽₂ X
  let : Finite (Module.Dual 𝔽₂ W) := Finite.of_injective (fun l : Module.Dual 𝔽₂ W => (l : W → 𝔽₂)) DFunLike.coe_injective
  let inc (l : X) : U := ⟨l.val, Submodule.subset_span l.property⟩
  have hcard := Nat.card_le_card_of_injective inc (fun a b he => Subtype.ext (congrArg (fun u : U => u.val) he))
  rw [Module.natCard_eq_pow_finrank (K := 𝔽₂) (V := U), Nat.card_zmod] at hcard
  have hdim : s-1-2 < Module.finrank 𝔽₂ U := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hcount.trans_le hcard)
  obtain ⟨f,hf,_,hind⟩ := Submodule.exists_fun_fin_finrank_span_eq 𝔽₂ X
  let j := Fin.castLEEmb (show s-2 ≤ Module.finrank 𝔽₂ U by omega)
  choose a b he using fun i : Fin (s - 2) => (hf (j i)).2
  let k (i : Fin (s - 2)) : SimsVariableWedgeKey d l :=
    fun w => (fun n => a i w (bV n), fun n => b i w (bV n))
  have hrow (i : Fin (s - 2)) : simsLeadingCovectorRow β bV (f (j i)) = simsVariableWedgeRow (k i) := by
    funext p
    change scalarLeadingForm β (f (j i)) (bV p.val.1) (bV p.val.2) = _
    simpa only [simsVariableWedgeRow, Finset.sum_apply, simsLeadingWedge, k] using
      he i (bV p.val.1) (bV p.val.2)
  refine ⟨k,fun i => ?_,?_⟩
  · rw [← hrow,← simsLeadingCovectorRow_range]
    exact ⟨f (j i),rfl⟩
  · have h := (hind.comp j j.injective).map' (simsLeadingCovectorRow β bV)
      (LinearMap.ker_eq_bot.mpr (simsLeadingCovectorRow_injective β bV halt hspan))
    change LinearIndependent 𝔽₂ (fun i => simsLeadingCovectorRow β bV (f (j i))) at h
    simpa only [hrow] using h

end Erdos1160.Higman

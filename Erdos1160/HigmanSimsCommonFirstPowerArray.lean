module

public import Erdos1160.HigmanSimsCommonFirstPowerRows
public import Erdos1160.HigmanSimsPowerArrayEncoding

/-!
# The common-first saving in the full bounded power-array alphabet
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

variable {m d c : ℕ} (P : SimsOuterProfile m d c)

private abbrev SquareCells := (Fin (P.layout.layerSize 1) × Fin (P.layout.layerSize 2)) ⊕
  (Fin (P.layout.layerSize 2) × Fin (P.layout.layerSize 3))

private def squareAddress : SquareCells P → Fin P.size × Fin P.size
  | .inl k => (P.layout.locate 1 k.1, P.layout.locate 2 k.2)
  | .inr k => (P.layout.locate 2 k.1, P.layout.locate 3 k.2)

private theorem squareAddress_weights (i : SquareCells P) :
    P.layout.weight (squareAddress P i).1 < P.layout.weight (squareAddress P i).2 ∧
      (P.layout.weight (squareAddress P i).2 = 2 ∨ P.layout.weight (squareAddress P i).2 = 3) := by
  cases i <;> simp [squareAddress, P.layout.locate_weight]

private theorem squareAddress_injective : Function.Injective (squareAddress P) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have hw := congrArg P.layout.weight h₁
  cases a <;> cases b <;> simp only [squareAddress, P.layout.locate_weight] at h₁ h₂ hw ⊢
  · exact congrArg Sum.inl (Prod.ext ((P.layout.locate _).injective h₁) ((P.layout.locate _).injective h₂))
  · cases hw
  · cases hw
  · exact congrArg Sum.inr (Prod.ext ((P.layout.locate _).injective h₁) ((P.layout.locate _).injective h₂))

private abbrev Raw := SimsBoundedPowerArray P.layout P.radixExponent

/-- Read a successor power block from a complete bounded array. -/
def simsBinaryPowerArrayBlock (x : SimsBoundedPowerArray P.layout P.radixExponent) (i : ℕ) (p : Fin (P.layout.layerSize i)) : SimsBinaryLayer P (i+1) :=
  fun q => (x.val (P.layout.locate i p) (P.layout.locate (i+1) q) : 𝔽₂)

/-- Full bounded arrays with the two observed blocks constrained by the mixed factor. -/
abbrev SimsCommonFirstPowerArray (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3)
    (f : Fin (P.layout.layerSize 1) → SimsBinaryLayer P 3) :=
  {x : SimsBoundedPowerArray P.layout P.radixExponent //
    (∀ p, B (simsBinaryPowerArrayBlock P x 1 p) = f p) ∧ ∀ q, simsBinaryPowerArrayBlock P x 2 q = B (Pi.basisFun 𝔽₂ _ q)}

private noncomputable def replaceDigits (x : Raw P) (v : SquareCells P → 𝔽₂) (p a : Fin P.size) : ℕ :=
  if h : (p,a) ∈ Set.range (squareAddress P) then (v (Classical.choose h)).val else x.val p a

private theorem replaceDigits_hit (x : Raw P) (v : SquareCells P → 𝔽₂) (i : SquareCells P) :
    replaceDigits P x v (squareAddress P i).1 (squareAddress P i).2 = (v i).val := by
  have h : squareAddress P i ∈ Set.range (squareAddress P) := Set.mem_range_self i
  have he : Classical.choose h = i := squareAddress_injective P (Classical.choose_spec h)
  simp only [replaceDigits, Prod.mk.eta, dite_eq_left h, he]

private noncomputable def replaceArray (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) (x : Raw P) (v : SquareCells P → 𝔽₂) : Raw P := by
  classical
  refine ⟨replaceDigits P x v, ?_, ?_, ?_⟩
  · intro p j q
    by_cases h : (p, P.layout.locate j q) ∈ Set.range (squareAddress P)
    · obtain ⟨i, hi⟩ := h
      have hq := congrArg (fun z => P.layout.weight z.2) hi
      change P.layout.weight (squareAddress P i).2 = P.layout.weight (P.layout.locate j q) at hq
      rw [P.layout.locate_weight] at hq
      have hex := (squareAddress_weights P i).2
      rw [hq] at hex
      have hb : P.radixExponent j q = 1 := by rcases hex with rfl | rfl; exact h₂ _; exact h₃ _
      have hh := replaceDigits_hit P x v i
      rw [hi] at hh
      rw [hh, hb, pow_one]
      exact (v i).val_lt
    · simpa only [replaceDigits, dite_eq_right h] using x.property.1 p j q
  · intro p a hn
    by_cases h : (p,a) ∈ Set.range (squareAddress P)
    · obtain ⟨i, hi⟩ := h
      have hw := (squareAddress_weights P i).1
      rw [hi] at hw
      exact lt_of_not_ge fun h => (not_lt_of_ge (P.layout.antitone_weight h)) hw
    · apply x.property.2.1
      simpa only [replaceDigits, dite_eq_right h] using hn
  · intro j p q
    have hn : (P.layout.locate j p, P.layout.locate j q) ∉ Set.range (squareAddress P) := by
      rintro ⟨i, hi⟩
      have hw := (squareAddress_weights P i).1
      rw [hi] at hw
      simp only [P.layout.locate_weight, lt_self_iff_false] at hw
    simpa only [replaceDigits, dite_eq_right hn] using x.property.2.2 j p q

private theorem block_val (i : ℕ) (h : ∀ j, P.radixExponent (i+1) j = 1) (x : Raw P)
    (p : Fin (P.layout.layerSize i)) (q : Fin (P.layout.layerSize (i+1))) :
    (simsBinaryPowerArrayBlock P x i p q).val = x.val (P.layout.locate i p) (P.layout.locate (i+1) q) := by
  apply ZMod.val_natCast_of_lt
  have hb := x.property.1 (P.layout.locate i p) (i+1) q
  rwa [h, pow_one] at hb

private theorem squareArray_product_le (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (h₃ : ∀ j, P.radixExponent 3 j = 1)
    (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3)
    (f : Fin (P.layout.layerSize 1) → SimsBinaryLayer P 3) :
    Nat.card (SimsCommonFirstPowerArray P B f) * Nat.card (SquareCells P → 𝔽₂) ≤
      Nat.card (Raw P) * Nat.card (SimsCommonFirstPowerBlocks P B f) := by
  let F := SimsCommonFirstPowerArray P B f
  let pair (x : F) : SimsCommonFirstPowerBlocks P B f :=
    ⟨(simsBinaryPowerArrayBlock P x.val 1, simsBinaryPowerArrayBlock P x.val 2), x.property⟩
  let encode (z : F × (SquareCells P → 𝔽₂)) := (replaceArray P h₂ h₃ z.1.val z.2, pair z.1)
  have hinj : Function.Injective encode := by
    rintro ⟨x, u⟩ ⟨y, v⟩ h
    have he := congrArg Prod.fst h
    have hp : pair x = pair y := congrArg Prod.snd h
    have hout (p a : Fin P.size) : replaceDigits P x.val u p a = replaceDigits P y.val v p a :=
      congrArg (fun z : Raw P => z.val p a) he
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext p a
      by_cases hcell : (p,a) ∈ Set.range (squareAddress P)
      · obtain ⟨i, hi⟩ := hcell
        have hr : x.val.val (squareAddress P i).1 (squareAddress P i).2 =
            y.val.val (squareAddress P i).1 (squareAddress P i).2 := by
          cases i with
          | inl k =>
            have h := congrArg (fun z : SimsCommonFirstPowerBlocks P B f => (z.val.1 k.1 k.2).val) hp
            exact ((block_val P 1 h₂ x.val k.1 k.2).symm.trans h).trans (block_val P 1 h₂ y.val k.1 k.2)
          | inr k =>
            have h := congrArg (fun z : SimsCommonFirstPowerBlocks P B f => (z.val.2 k.1 k.2).val) hp
            exact ((block_val P 2 h₃ x.val k.1 k.2).symm.trans h).trans (block_val P 2 h₃ y.val k.1 k.2)
        rwa [hi] at hr
      · simpa only [replaceDigits, dite_eq_right hcell] using hout p a
    · funext i
      apply ZMod.val_injective
      exact (replaceDigits_hit P x.val u i).symm.trans
        ((hout _ _).trans (replaceDigits_hit P y.val v i))
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective encode hinj

/-- The fixed first bracket and common mixed factors save one third-layer digit
per first and second mark, with all later power rows included. -/
theorem card_simsCommonFirstPowerArray_le (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (h₃ : ∀ j, P.radixExponent 3 j = 1)
    (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3) (hB : Function.Surjective B)
    (f : Fin (P.layout.layerSize 1) → SimsBinaryLayer P 3) :
    Nat.card (SimsCommonFirstPowerArray P B f) ≤
      2 ^ (simsPowerArrayExponent P.layout P.radixExponent c - (d + P.layout.layerSize 2) * P.layout.layerSize 3) := by
  let r := P.layout.layerSize 2
  let t := P.layout.layerSize 3
  let e := simsPowerArrayExponent P.layout P.radixExponent c
  let n := Nat.card (SimsCommonFirstPowerArray P B f)
  have hd := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hB, finrank_top] at hd
  simp only [SimsBinaryLayer, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  change t + Module.finrank 𝔽₂ B.ker = r at hd
  have htr : t ≤ r := by omega
  have hpos (i : ℕ) (j : Fin (P.layout.layerSize i)) : 0 < P.radixExponent i j :=
    P.1.one_le_blocksFun (P.layout.locate i j)
  have hraw : Nat.card (Raw P) ≤ 2 ^ e :=
    (Nat.card_le_card_of_injective _ (simsPowerArraysEmbedding P.radixExponent P.2.1.val.property).injective).trans_eq
      (card_simsPowerArrayAlphabet P.radixExponent hpos)
  have hexp : d * r + r * t = (d+r)*t + (r-t)*d := by
    have h := Nat.sub_add_cancel htr
    calc
      d*r+r*t = d*((r-t)+t)+r*t := congrArg (fun a => d*a+r*t) h.symm
      _ = _ := by ring
  have hcells : Nat.card (SquareCells P → 𝔽₂) = 2 ^ (d*r+r*t) := by
    rw [Nat.card_fun, Nat.card_zmod, SquareCells, Nat.card_sum, Nat.card_prod, Nat.card_prod]
    simp only [Nat.card_fin, P.2.1.property, r, t]
  have h := (squareArray_product_le P h₂ h₃ B f).trans
    (Nat.mul_le_mul hraw (card_simsCommonFirstPowerBlocks_le P B hB f))
  rw [hcells, hexp, pow_add, ← Nat.mul_assoc] at h
  have hcount : n * 2^((d+r)*t) ≤ 2^e := Nat.le_of_mul_le_mul_right h (by positivity)
  by_cases he : (d+r)*t ≤ e
  · have h' : n * 2^((d+r)*t) ≤ 2^(e-(d+r)*t) * 2^((d+r)*t) :=
      hcount.trans_eq (by rw [← pow_add, Nat.sub_add_cancel he])
    exact Nat.le_of_mul_le_mul_right h' (by positivity)
  · have h' : n * 2^((d+r)*t) ≤ 1 * 2^((d+r)*t) := by
      simpa only [one_mul] using hcount.trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_ge he))
    change n ≤ 2^(e-(d+r)*t)
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge he), pow_zero]
    exact Nat.le_of_mul_le_mul_right h' (by positivity)


/-- The realized full power array belongs to the counted family at its own
leading table, common mixed factors and choice of active first-layer vector. -/
theorem SimsOuterProfile.Witness.exists_commonFirstPowerArray
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)
    (D : W.BinaryLeadingData) (J : ∀ t, W.BinaryScalarJacobiData D t)
    (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1)) (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3)
    (hf : ∀ t x y, (J t).action x y = α x * B y t) (u : SimsBinaryLayer P 1) (hu : α u = 1)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) :
    ∃ a : SimsCommonFirstPowerArray P B (fun p =>
      if α (Pi.basisFun 𝔽₂ _ p) = 0 then B (D.pairing u (Pi.basisFun 𝔽₂ _ p)) else 0),
      W.chart.power = a.val.val := by
  have heven (i : ℕ) (p q : Fin (P.layout.layerSize i)) :
      Even (W.chart.power (P.layout.locate i p) (P.layout.locate i q)) := by
    have hi : 0 < i := (P.layout.min_weight (P.layout.locate i p)).trans_eq (P.layout.locate_weight i p)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact W.even j p q
  let a := W.chart.toBoundedPowerArray P.radixExponent W.radix W.boundedPower heven
  exact ⟨⟨a, W.commonFirst_storedPowerRows J α B hf u hu h₁ h₂ h₃⟩, rfl⟩

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_simsCommonFirstPowerArray_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsCommonFirstPowerArray_le

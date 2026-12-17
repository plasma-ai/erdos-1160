module

public import Erdos1160.NormalizedElementaryActiveExtension

import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import Mathlib.Tactic.Group

/-!
# Coupled normalized data over an abelian kernel

After choosing the active swap from the norm quotient, the passive square is
restricted to a fibre of the deviation map. Count these two choices together.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

private theorem card_activeSwapRepresentatives_of_norm_ker_le {N : Type*} [CommGroup N] [Finite N]
    (α : MulAut N) (hα : α ≠ 1) (hα2 : α ^ 2 = 1) (r : ℕ)
    (hk : Nat.card (activeNorm α).ker ≤ 2 * r) :
    Nat.card (activeSwapRepresentatives α hα2) ≤ r := by
  let K := (activeNorm α).ker
  let D := (activeDeviation α hα2).range
  have hd : 2 ≤ Nat.card D := by
    apply (D.one_lt_card_iff_ne_bot).mpr
    intro h
    apply hα
    ext c
    have hm : activeDeviation α hα2 c ∈ D := ⟨c, rfl⟩
    rw [h, Subgroup.mem_bot] at hm
    have hm' := congrArg Subtype.val hm
    change c * (α c)⁻¹ = 1 at hm'
    exact (mul_inv_eq_one.mp hm').symm
  have hproduct : Nat.card (K ⧸ D) * Nat.card D = Nat.card K :=
    D.card_eq_card_quotient_mul_card_subgroup.symm
  have hquot : Nat.card (K ⧸ D) ≤ r := by
    have hle := (Nat.mul_le_mul_left (Nat.card (K ⧸ D)) hd).trans_eq hproduct
    change Nat.card K ≤ 2 * r at hk
    omega
  exact (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hquot

private abbrev RestrictedActivePair {N : Type*} [CommGroup N] (α : MulAut N) (R : Set N) :=
  {p : (activePairRelation α).ker // p.val.2 ∈ R}

private theorem card_restrictedActivePair_le {N : Type*} [CommGroup N] [Finite N]
    (α : MulAut N) (R : Set N) :
    Nat.card (RestrictedActivePair α R) ≤ Nat.card R * Nat.card {z : N // α z = z} := by
  classical
  let F (b : R) := {a : N // (a, b.val) ∈ (activePairRelation α).ker}
  let Fixed := {z : N // α z = z}
  have hF (b : R) : Nat.card (F b) ≤ Nat.card Fixed := by
    by_cases h : Nonempty (F b)
    · obtain ⟨a₀⟩ := h
      have hrel (a : F b) : α a.val = (b.val ^ 2)⁻¹ * a.val := by
        have h := a.property
        change α a.val * a.val⁻¹ * b.val ^ 2 = 1 at h
        calc
          _ = (α a.val * a.val⁻¹ * b.val ^ 2) * (b.val ^ 2)⁻¹ * a.val := by group
          _ = _ := by rw [h, one_mul]
      let f (a : F b) : Fixed := ⟨a.val * a₀.val⁻¹, by
        rw [map_mul, map_inv, hrel a, hrel a₀, mul_inv_rev]
        calc
          _ = (b.val ^ 2)⁻¹ * (a.val * a₀.val⁻¹) * b.val ^ 2 := by group
          _ = _ := by rw [mul_comm (b.val ^ 2)⁻¹, inv_mul_cancel_right]⟩
      exact Nat.card_le_card_of_injective f fun a a' hh =>
        Subtype.ext (mul_right_cancel (congrArg (fun q : Fixed => q.val) hh))
    · let : IsEmpty (F b) := not_nonempty_iff.mp h
      simp
  let f (p : RestrictedActivePair α R) : Σ b : R, F b :=
    ⟨⟨p.val.val.2, p.property⟩, ⟨p.val.val.1, p.val.property⟩⟩
  have hinj : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg (fun w : Σ b : R, F b => w.2.val) h)
      (congrArg (fun w : Σ b : R, F b => w.1.val) h)
  let : Fintype R := Fintype.ofFinite _
  calc
    _ ≤ Nat.card (Σ b : R, F b) := Nat.card_le_card_of_injective f hinj
    _ = ∑ b : R, Nat.card (F b) := Nat.card_sigma
    _ ≤ ∑ _b : R, Nat.card Fixed := sum_le_sum fun b _ => hF b
    _ = _ := by simp [Nat.card_eq_fintype_card, Fixed]

private abbrev SixPassiveSwapPosition :=
  {p : ElementarySwapPosition (Fin 6) // p.val.1 ≠ 0}

private def sixActiveSwapPosition (i : Fin 5) : ElementarySwapPosition (Fin 6) :=
  ⟨(0, i.succ), Fin.succ_pos _⟩

private theorem gWith_coupled_restricted_active_six_lifts_le {N Q : Type} [CommGroup N] [CommGroup Q]
    [Finite N] (P : FiniteGrp.{0} → Prop) (n f p : ℕ) (α : MulAut N) (R : Set N)
    (hfixed : Nat.card {z : N // α z = z} ≤ f) (hpair : Nat.card (RestrictedActivePair α R) ≤ p)
    (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 6 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ (∀ i ≠ 0, S.conjAct (x i) = 1) ∧
        ∀ i ≠ 0, ∃ b : R, x i * x 0 = S.inl b * (x 0 * x i)) :
    gWith P n ≤ f * (p ^ 5 * f ^ 10) := by
  classical
  let C := classesWith P n
  let : Finite C := (classesWith_finite P n).to_subtype
  let Fixed := {z : N // α z = z}
  let Pair := RestrictedActivePair α R
  let Code := Fixed × (Fin 5 → Pair) × (SixPassiveSwapPosition → Fixed)
  have hrep (c : C) : ∃ E : FiniteGrp.{0}, Nat.card E = n ∧ P E ∧ cls E = c.val := by
    obtain ⟨E, ⟨hE, hPE⟩, hcls⟩ := c.property
    exact ⟨E, hE, hPE, hcls⟩
  choose E hE hPE hcls using hrep
  choose S x hbij hactive hpassive hactiveR using fun c => hP (E c) (hE c) (hPE c)
  have hsquare (c : C) (i : Fin 6) : ∃ a : N, x c i ^ 2 = (S c).inl a := by
    have hk : x c i ^ 2 ∈ (S c).rightHom.ker := by
      change (S c).rightHom (x c i ^ 2) = 1
      rw [map_pow, hQ]
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp ((S c).range_inl_eq_ker_rightHom ▸ hk)
    exact ⟨a, ha.symm⟩
  have hswap (c : C) (p : ElementarySwapPosition (Fin 6)) :
      ∃ b : N, x c p.val.2 * x c p.val.1 = (S c).inl b * (x c p.val.1 * x c p.val.2) := by
    let y := x c p.val.1
    let z := x c p.val.2
    have hk : z * y * (y * z)⁻¹ ∈ (S c).rightHom.ker := by
      change (S c).rightHom (z * y * (y * z)⁻¹) = 1
      simp only [map_mul, map_inv]
      rw [mul_comm ((S c).rightHom z) ((S c).rightHom y), mul_inv_cancel]
    obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp ((S c).range_inl_eq_ker_rightHom ▸ hk)
    exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩
  choose a ha using hsquare
  choose b hb using hswap
  have hbR (c : C) (i : Fin 5) : b c (sixActiveSwapPosition i) ∈ R := by
    obtain ⟨v, hv⟩ := hactiveR c i.succ (Fin.succ_ne_zero _)
    have heq : b c (sixActiveSwapPosition i) = v :=
      (S c).inl_injective (mul_right_cancel ((hb c (sixActiveSwapPosition i)).symm.trans hv))
    exact heq.symm ▸ v.property
  let code (c : C) : Code :=
    (⟨a c 0, by
      have h := fixed_square_of_active_lift (S c) (x c 0) (a c 0) (ha c 0)
      rwa [hactive c] at h⟩,
     fun i => ⟨⟨(a c i.succ, b c (sixActiveSwapPosition i)),
      activePairRelation_of_lifts (S c) (x c 0) (x c i.succ) α (hactive c)
        (hpassive c i.succ (Fin.succ_ne_zero _)) _ _ (ha c i.succ) (hb c (sixActiveSwapPosition i))⟩, hbR c i⟩,
     fun p => ⟨b c p.val, by
      have hj : p.val.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.val.property)
      have h := fixed_swap_of_passive_lifts (S c) (x c 0) (x c p.val.val.1) (x c p.val.val.2)
        (hpassive c _ p.property) (hpassive c _ hj) (b c p.val) (hb c p.val)
      rwa [hactive c] at h⟩)
  have hinj : Function.Injective code := by
    intro c c' h
    have ha' (i : Fin 6) : a c i = a c' i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact congrArg (fun d : Code => d.1.val) h
      · exact congrArg (fun d : Code => (d.2.1 j).val.val.1) h
    have hb' (p : ElementarySwapPosition (Fin 6)) : b c p = b c' p := by
      by_cases hp : p.val.1 = 0
      · have hpos : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
        let j := p.val.2.pred hpos
        have heq : p = sixActiveSwapPosition j := by
          apply Subtype.ext
          exact Prod.ext hp (Fin.succ_pred p.val.2 hpos).symm
        rw [heq]
        exact congrArg (fun d : Code => (d.2.1 j).val.val.2) h
      · exact congrArg (fun d : Code => (d.2.2 ⟨p, hp⟩).val) h
    have hact (i : Fin 6) : (S c).conjAct (x c i) = (S c').conjAct (x c' i) := by
      by_cases hi : i = 0
      · subst i; rw [hactive, hactive]
      · rw [hpassive c i hi, hpassive c' i hi]
    have he := mulEquiv_of_same_elementary_lifts (S c) (S c') (x c) (x c') hact
      (fun i => ⟨a c i, ha c i, by simpa only [ha' i] using ha c' i⟩)
      (fun i j hij => by
        let p : ElementarySwapPosition (Fin 6) := ⟨(i, j), hij⟩
        exact ⟨b c p, hb c p, by simpa only [hb' p] using hb c' p⟩)
      (hbij c) (hbij c')
    exact Subtype.ext ((hcls c).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls c')))
  change Nat.card C ≤ _
  refine (Nat.card_le_card_of_injective code hinj).trans ?_
  change Nat.card (Fixed × (Fin 5 → Pair) × (SixPassiveSwapPosition → Fixed)) ≤ _
  have hslots : Nat.card SixPassiveSwapPosition = 10 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, hslots]
  exact Nat.mul_le_mul hfixed (Nat.mul_le_mul (Nat.pow_le_pow_left hpair _)
    (Nat.pow_le_pow_left hfixed _))

/-- The norm quotient bounds the six-generator chart over any abelian order-eight kernel. -/
private theorem gWith_coupled_normalized_active_six_lifts_le {N Q : Type}
    [CommGroup N] [CommGroup Q] [Finite N] (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hN : Nat.card N = 8) (α : MulAut N) (hα : α ≠ 1) (hα2 : α ^ 2 = 1)
    (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 6 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1)
    (r : ℕ) (hker : Nat.card (activeNorm α).ker ≤ 2 * r) :
    gWith P n ≤ 4 * ((4 * r) ^ 5 * 4 ^ 10) := by
  have hf := card_fixed_automorphism_order_eight_le hN α hα
  have hr := card_activeSwapRepresentatives_of_norm_ker_le α hα hα2 r hker
  have hp := (card_restrictedActivePair_le α (activeSwapRepresentatives α hα2)).trans
    ((Nat.mul_le_mul hr hf).trans_eq (mul_comm r 4))
  apply gWith_coupled_restricted_active_six_lifts_le P n 4 (4 * r) α
    (activeSwapRepresentatives α hα2) hf hp hQ
  intro E hE hPE
  obtain ⟨S, x, hbij, hactive, hpassive⟩ := hP E hE hPE
  obtain ⟨y, hbij', h0, hpassive', hsw⟩ :=
    exists_normalized_elementary_lifts S x α hα2 hQ hbij hactive hpassive
  exact ⟨S, y, hbij', h0 ▸ hactive, hpassive', hsw⟩


/-- A nontrivial norm leaves at most two representatives for each active swap. -/
theorem gWith_normalized_single_active_six_nontrivial_norm_le {N Q : Type}
    [CommGroup N] [CommGroup Q] [Finite N] (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hN : Nat.card N = 8) (α : MulAut N) (hα : α ≠ 1) (hα2 : α ^ 2 = 1)
    (hQ : ∀ q : Q, q ^ 2 = 1) (hnorm : ∃ b : N, b * α b ≠ 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 6 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1) :
    gWith P n ≤ 2 ^ 37 := by
  have hker : Nat.card (activeNorm α).ker ≤ 2 * 2 := by
    obtain ⟨b, hb⟩ := hnorm
    have hne : (activeNorm α).range ≠ ⊥ := by
      intro h
      have hmem : activeNorm α b ∈ (activeNorm α).range := ⟨b, rfl⟩
      rw [h, Subgroup.mem_bot] at hmem
      exact hb hmem
    have hsize : 2 ≤ Nat.card (activeNorm α).range :=
      ((activeNorm α).range.one_lt_card_iff_ne_bot).mpr hne
    have hprod := Subgroup.card_ker_mul_card_range (activeNorm α)
    rw [hN] at hprod
    have hle := (Nat.mul_le_mul_left (Nat.card (activeNorm α).ker) hsize).trans_eq hprod
    omega
  exact (gWith_coupled_normalized_active_six_lifts_le P n hN α hα hα2 hQ hP 2 hker).trans (by decide)

/-- For any nontrivial involution, the normalized rank-six chart uses at most forty-two bits. -/
theorem gWith_normalized_single_active_six_lifts_le {N Q : Type}
    [CommGroup N] [CommGroup Q] [Finite N] (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hN : Nat.card N = 8) (α : MulAut N) (hα : α ≠ 1) (hα2 : α ^ 2 = 1)
    (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 6 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1) :
    gWith P n ≤ 2 ^ 42 := by
  have hker : Nat.card (activeNorm α).ker ≤ 2 * 4 := by
    rw [show 2 * 4 = 8 by decide, ← hN]
    exact Nat.card_le_card_of_injective (fun z : (activeNorm α).ker => z.val) Subtype.val_injective
  exact (gWith_coupled_normalized_active_six_lifts_le P n hN α hα hα2 hQ hP 4 hker).trans (by decide)

/-- When only two kernel elements are fixed, all normalized six-generator
charts over the order-eight kernel use at most twenty-one bits. -/
theorem gWith_normalized_single_active_six_small_fixed_le {N Q : Type}
    [CommGroup N] [CommGroup Q] [Finite N] (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hN : Nat.card N = 8) (α : MulAut N) (hα2 : α ^ 2 = 1)
    (hf : Nat.card {z : N // α z = z} ≤ 2) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 6 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1) :
    gWith P n ≤ 2 ^ 21 := by
  let K := (activeNorm α).ker
  let δ := activeDeviation α hα2
  let D := δ.range
  let R := activeSwapRepresentatives α hα2
  have hδker : Nat.card δ.ker ≤ 2 := by
    let f (a : δ.ker) : {z : N // α z = z} := ⟨a.val, by
      have h := congrArg (fun z : K => z.val) a.property
      change a.val * (α a.val)⁻¹ = 1 at h
      exact (mul_inv_eq_one.mp h).symm⟩
    have hinj : Function.Injective f := fun a b h =>
      Subtype.ext (congrArg (fun z : {z : N // α z = z} => z.val) h)
    exact (Nat.card_le_card_of_injective f hinj).trans hf
  have hd : 4 ≤ Nat.card D := by
    by_contra! h
    have hprod : Nat.card δ.ker * Nat.card D = Nat.card N := Subgroup.card_ker_mul_card_range δ
    rw [hN] at hprod
    have hsmall := Nat.mul_le_mul hδker (show Nat.card D ≤ 3 by omega)
    omega
  have hk : Nat.card K ≤ 8 := by
    rw [← hN]
    exact Nat.card_le_card_of_injective (fun z : K => z.val) Subtype.val_injective
  have hr : Nat.card R ≤ 2 := by
    have hquot : Nat.card (K ⧸ D) ≤ 2 := by
      have hprod : Nat.card (K ⧸ D) * Nat.card D = Nat.card K :=
        D.card_eq_card_quotient_mul_card_subgroup.symm
      have hlarge := (Nat.mul_le_mul_left (Nat.card (K ⧸ D)) hd).trans_eq hprod
      omega
    exact (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hquot
  have hp := (card_restrictedActivePair_le α R).trans (Nat.mul_le_mul hr hf)
  suffices h : gWith P n ≤ 2 * (4 ^ 5 * 2 ^ 10) from h.trans (by decide)
  apply gWith_coupled_restricted_active_six_lifts_le P n 2 4 α R hf hp hQ
  intro E hE hPE
  obtain ⟨S, x, hbij, hactive, hpassive⟩ := hP E hE hPE
  obtain ⟨y, hbij', h0, hpassive', hsw⟩ :=
    exists_normalized_elementary_lifts S x α hα2 hQ hbij hactive hpassive
  exact ⟨S, y, hbij', h0 ▸ hactive, hpassive', hsw⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_normalized_single_active_six_nontrivial_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normalized_single_active_six_nontrivial_norm_le

/-- info: 'Erdos1160.gWith_normalized_single_active_six_lifts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normalized_single_active_six_lifts_le

/-- info: 'Erdos1160.gWith_normalized_single_active_six_small_fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normalized_single_active_six_small_fixed_le

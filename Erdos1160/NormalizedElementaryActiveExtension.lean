module

public import Erdos1160.CoupledActiveExtension

import all Erdos1160.CoupledActiveExtension
import all Erdos1160.SingleActiveExtension
import Mathlib.Tactic.Group

/-!
# Normalized active swaps over an elementary abelian kernel

A passive lift can be changed within its kernel coset. The active swap can
therefore be chosen from representatives of the norm kernel modulo the
image of the deviation map.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

private def activeNorm {N : Type*} [CommGroup N] (α : MulAut N) : N →* N where
  toFun b := b * α b
  map_one' := by simp
  map_mul' b c := by simp only [map_mul]; ac_rfl

private def activeDeviation {N : Type*} [CommGroup N] (α : MulAut N) (hα2 : α ^ 2 = 1) :
    N →* (activeNorm α).ker where
  toFun c := ⟨c * (α c)⁻¹, by
    have h : α (α c) = c := by
      simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using DFunLike.congr_fun hα2 c
    change c * (α c)⁻¹ * α (c * (α c)⁻¹) = 1
    rw [map_mul, map_inv, h]
    group⟩
  map_one' := by ext; simp
  map_mul' a b := by
    apply Subtype.ext
    change a * b * (α (a * b))⁻¹ = (a * (α a)⁻¹) * (b * (α b)⁻¹)
    simp only [map_mul, mul_inv_rev]
    ac_rfl

private noncomputable def activeSwapRepresentatives {N : Type*} [CommGroup N]
    (α : MulAut N) (hα2 : α ^ 2 = 1) : Set N :=
  Set.range (fun q : ((activeNorm α).ker ⧸ (activeDeviation α hα2).range) =>
    ((QuotientGroup.mk'_surjective (activeDeviation α hα2).range q).choose).val)

private theorem card_fixed_automorphism_order_eight_le {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 8) (α : MulAut N) (hα : α ≠ 1) :
    Nat.card {z : N // α z = z} ≤ 4 := by
  let H := α.toMonoidHom.eqLocus (MonoidHom.id N)
  have hne : H ≠ ⊤ := by
    intro h
    apply hα
    ext z
    exact (show z ∈ H from h ▸ Subgroup.mem_top z)
  have hidx : 2 ≤ H.index := Subgroup.one_lt_index_of_ne_top hne
  have hmul := Nat.mul_le_mul_left (Nat.card H) hidx
  rw [H.card_mul_index, hN] at hmul
  change Nat.card H ≤ 4
  omega

private theorem card_activeSwapRepresentatives_le {N : Type*} [CommGroup N] [Finite N]
    (hN : Nat.card N = 8) (hpow : ∀ a : N, a ^ 2 = 1)
    (α : MulAut N) (hα : α ≠ 1) (hα2 : α ^ 2 = 1) :
    Nat.card (activeSwapRepresentatives α hα2) ≤ 2 := by
  let K := (activeNorm α).ker
  let D := (activeDeviation α hα2).range
  have hfix := card_fixed_automorphism_order_eight_le hN α hα
  have hk : Nat.card K ≤ 4 := by
    let f (b : K) : {z : N // α z = z} := ⟨b.val, by
      have hb := b.property
      change b.val * α b.val = 1 at hb
      have hi : b.val⁻¹ = b.val := by
        exact inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hpow b.val)
      exact (eq_inv_of_mul_eq_one_right hb).trans hi⟩
    have hinj : Function.Injective f := fun x y h =>
      Subtype.ext (congrArg (fun z : {z : N // α z = z} => z.val) h)
    have hcard := Nat.card_le_card_of_injective f hinj
    omega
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
  have hquot : Nat.card (K ⧸ D) ≤ 2 := by
    by_contra! h
    have hlarge := Nat.mul_le_mul h hd
    omega
  exact (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hquot

private theorem exists_activeSwapRepresentative {N : Type*} [CommGroup N]
    (α : MulAut N) (hα2 : α ^ 2 = 1) (b : (activeNorm α).ker) :
    ∃ c : N, c * (α c)⁻¹ * b.val ∈ activeSwapRepresentatives α hα2 := by
  let D := (activeDeviation α hα2).range
  let q := QuotientGroup.mk' D b
  let r := (QuotientGroup.mk'_surjective D q).choose
  have hr : QuotientGroup.mk' D r = QuotientGroup.mk' D b :=
    (QuotientGroup.mk'_surjective D q).choose_spec
  have hd : r / b ∈ D := QuotientGroup.eq_iff_div_mem.mp hr
  obtain ⟨c, hc⟩ := hd
  have hc' : c * (α c)⁻¹ = r.val / b.val := congrArg Subtype.val hc
  refine ⟨c, ⟨q, ?_⟩⟩
  change r.val = c * (α c)⁻¹ * b.val
  rw [hc', div_mul_cancel]

private theorem activeSwap_mem_norm_ker {N E Q : Type*} [CommGroup N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (x y : E) (α : MulAut N) (hx : S.conjAct x = α)
    (hy : S.conjAct y = 1) (a b : N) (ha : x ^ 2 = S.inl a)
    (hb : y * x = S.inl b * (x * y)) : b ∈ (activeNorm α).ker := by
  have hyx : MulAut.conj y x = S.inl b * x := by
    change y * x * y⁻¹ = S.inl b * x
    rw [hb]; group
  have hfix : MulAut.conj y (x ^ 2) = x ^ 2 := by
    rw [ha]
    change y * S.inl a * y⁻¹ = S.inl a
    rw [← S.inl_conjAct_comm, hy, MulAut.one_apply]
  have hm : S.inl (α b) * x = x * S.inl b := by
    rw [← hx, S.inl_conjAct_comm]
    group
  have hs : (S.inl b * x) ^ 2 = S.inl (b * α b) * x ^ 2 := by
    calc
      _ = S.inl b * ((x * S.inl b) * x) := by rw [pow_two]; group
      _ = S.inl b * ((S.inl (α b) * x) * x) := by rw [hm]
      _ = _ := by rw [map_mul, pow_two]; group
  have h := map_pow (MulAut.conj y) x 2
  rw [hfix, hyx, hs] at h
  have h' : S.inl (b * α b) = 1 := mul_right_cancel (by simpa only [one_mul] using h.symm)
  exact S.inl_injective (h'.trans (map_one _).symm)

private theorem change_activeSwap {N E Q : Type*} [CommGroup N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (x y : E) (α : MulAut N) (hx : S.conjAct x = α)
    (b c : N) (hb : y * x = S.inl b * (x * y)) :
    (S.inl c * y) * x = S.inl (c * (α c)⁻¹ * b) * (x * (S.inl c * y)) := by
  have hm : S.inl (α c) * x = x * S.inl c := by
    rw [← hx, S.inl_conjAct_comm]
    group
  have h : (c * (α c)⁻¹ * b) * α c = c * b := by
    rw [mul_assoc c, mul_comm ((α c)⁻¹) b, mul_assoc, inv_mul_cancel_right]
  calc
    _ = S.inl c * (y * x) := mul_assoc _ _ _
    _ = S.inl c * (S.inl b * (x * y)) := by rw [hb]
    _ = S.inl ((c * (α c)⁻¹ * b) * α c) * (x * y) := by rw [h, map_mul, mul_assoc]
    _ = S.inl (c * (α c)⁻¹ * b) * (S.inl (α c) * (x * y)) := by rw [map_mul, mul_assoc]
    _ = _ := by rw [← mul_assoc (S.inl (α c)), hm, mul_assoc x]

private theorem elementaryExtensionWord_bijective_congr {N E Q ι : Type*}
    [Group N] [Group E] [Group Q] [LT ι] (S : GroupExtension N E Q) (x y : ι → E)
    (hxy : ∀ i, S.rightHom (y i) = S.rightHom (x i))
    (hbij : Function.Bijective (elementaryExtensionWord S x)) :
    Function.Bijective (elementaryExtensionWord S y) := by
  classical
  have hw (w : List ι) : S.rightHom ((w.map y).prod) = S.rightHom ((w.map x).prod) := by
    induction w with
    | nil => simp
    | cons i w ih => simp only [List.map_cons, List.prod_cons, map_mul, hxy i, ih]
  have hker (w : OrderedExtensionWords ι) : ∃ c : N,
      (w.val.map y).prod = S.inl c * (w.val.map x).prod := by
    have hk : (w.val.map y).prod * ((w.val.map x).prod)⁻¹ ∈ S.rightHom.ker := by
      change S.rightHom ((w.val.map y).prod * ((w.val.map x).prod)⁻¹) = 1
      rw [map_mul, map_inv, hw, mul_inv_cancel]
    obtain ⟨c, hc⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
    exact ⟨c, by rw [hc, inv_mul_cancel_right]⟩
  choose c hc using hker
  let e : N × OrderedExtensionWords ι ≃ N × OrderedExtensionWords ι :=
    { toFun := fun p => (p.1 * c p.2, p.2)
      invFun := fun p => (p.1 * (c p.2)⁻¹, p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  have he : elementaryExtensionWord S y = elementaryExtensionWord S x ∘ e := by
    funext p
    change S.inl p.1 * (p.2.val.map y).prod = S.inl (p.1 * c p.2) * (p.2.val.map x).prod
    rw [hc p.2, map_mul, mul_assoc]
  rw [he]
  exact hbij.comp e.bijective

private theorem exists_normalized_elementary_lifts {N E Q : Type} [CommGroup N] [Group E]
    [CommGroup Q] (S : GroupExtension N E Q) (x : Fin 6 → E) (α : MulAut N)
    (hα2 : α ^ 2 = 1) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hactive : S.conjAct (x 0) = α) (hpassive : ∀ i ≠ 0, S.conjAct (x i) = 1) :
    ∃ y : Fin 6 → E, Function.Bijective (elementaryExtensionWord S y) ∧
      y 0 = x 0 ∧ (∀ i ≠ 0, S.conjAct (y i) = 1) ∧
      ∀ i ≠ 0, ∃ b : activeSwapRepresentatives α hα2,
        y i * y 0 = S.inl b * (y 0 * y i) := by
  have hk : x 0 ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x 0 ^ 2) = 1
    rw [map_pow, hQ]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  have hsw (i : Fin 6) (hi : i ≠ 0) : ∃ c : N, ∃ b : activeSwapRepresentatives α hα2,
      (S.inl c * x i) * x 0 = S.inl b * (x 0 * (S.inl c * x i)) := by
    have hk' : x i * x 0 * (x 0 * x i)⁻¹ ∈ S.rightHom.ker := by
      change S.rightHom (x i * x 0 * (x 0 * x i)⁻¹) = 1
      simp only [map_mul, map_inv]
      rw [mul_comm (S.rightHom (x i)) (S.rightHom (x 0)), mul_inv_cancel]
    obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk')
    have hb' : x i * x 0 = S.inl b * (x 0 * x i) := by rw [hb, inv_mul_cancel_right]
    have hn := activeSwap_mem_norm_ker S (x 0) (x i) α hactive (hpassive i hi) a b ha.symm hb'
    obtain ⟨c, hc⟩ := exists_activeSwapRepresentative α hα2 ⟨b, hn⟩
    exact ⟨c, ⟨c * (α c)⁻¹ * b, hc⟩, change_activeSwap S _ _ α hactive b c hb'⟩
  choose c b hb using hsw
  let y (i : Fin 6) := if hi : i = 0 then x 0 else S.inl (c i hi) * x i
  have h0 : y 0 = x 0 := by simp [y]
  refine ⟨y, elementaryExtensionWord_bijective_congr S x y ?_ hbij, h0, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i; rw [h0]
    · simp [y, hi, S.rightHom_inl]
  · intro i hi
    have htrivial (c : N) : S.conjAct (S.inl c) = 1 := by
      ext z
      apply S.inl_injective
      rw [S.inl_conjAct_comm, MulAut.one_apply, ← map_mul, ← map_inv, ← map_mul,
        mul_comm c z, mul_inv_cancel_right]
    simp only [y, dite_eq_right hi, map_mul, htrivial, hpassive i hi, one_mul]
  · intro i hi
    exact ⟨b i hi, by simpa only [h0, y, dite_eq_right hi] using hb i hi⟩

/-- Over an elementary abelian kernel of order eight, normalizing the active
swaps reduces the marked six-generator chart to at most thirty-seven bits. -/
theorem gWith_normalized_elementary_single_active_six_lifts_le {N Q : Type}
    [CommGroup N] [CommGroup Q] [Finite N] (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hN : Nat.card N = 8) (hN2 : ∀ a : N, a ^ 2 = 1)
    (α : MulAut N) (hα : α ≠ 1) (hα2 : α ^ 2 = 1) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 6 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1) :
    gWith P n ≤ 2 ^ 37 := by
  let Fixed : Set N := {z | α z = z}
  let B (p : ElementarySwapPosition (Fin 6)) : Set N :=
    if p.val.1 = 0 then activeSwapRepresentatives α hα2 else Fixed
  let action (i : Fin 6) : MulAut N := if i = 0 then α else 1
  have hchart := gWith_elementary_extension_chart_le P n action (fun i => Fixed) B (by
    intro E hE hPE
    obtain ⟨S, x, hbij, hactive, hpassive⟩ := hP E hE hPE
    obtain ⟨y, hbij', h0, hpassive', hsw⟩ :=
      exists_normalized_elementary_lifts S x α hα2 hQ hbij hactive hpassive
    have hactive' : S.conjAct (y 0) = α := h0 ▸ hactive
    refine ⟨S, y, hbij', fun i => ?_, fun i => ?_, fun p => ?_⟩
    · by_cases hi : i = 0
      · simpa [action, hi] using hactive'
      · simpa [action, hi] using hpassive' i hi
    · have hk : y i ^ 2 ∈ S.rightHom.ker := by
        change S.rightHom (y i ^ 2) = 1
        rw [map_pow, hQ]
      obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
      have hfix : α a = a := by
        by_cases hi : i = 0
        · subst i
          have h := fixed_square_of_active_lift S (y 0) a ha.symm
          rwa [hactive'] at h
        · obtain ⟨b, hb⟩ := hsw i hi
          have h := activePairRelation_of_lifts S (y 0) (y i) α hactive'
            (hpassive' i hi) a b ha.symm hb
          change α a * a⁻¹ * (b : N) ^ 2 = 1 at h
          rwa [hN2, mul_one, mul_inv_eq_one] at h
      exact ⟨⟨a, hfix⟩, ha.symm⟩
    · have hj : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
      by_cases hi : p.val.1 = 0
      · obtain ⟨b, hb⟩ := hsw p.val.2 hj
        exact ⟨⟨b, by simp [B, hi]⟩, by simpa only [hi] using hb⟩
      · let u := y p.val.1
        let v := y p.val.2
        have hk : v * u * (u * v)⁻¹ ∈ S.rightHom.ker := by
          change S.rightHom (v * u * (u * v)⁻¹) = 1
          simp only [map_mul, map_inv]
          rw [mul_comm (S.rightHom v) (S.rightHom u), mul_inv_cancel]
        obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
        have hb' : v * u = S.inl b * (u * v) := by rw [hb, inv_mul_cancel_right]
        have hfix := fixed_swap_of_passive_lifts S (y 0) u v (hpassive' _ hi) (hpassive' _ hj) b hb'
        rw [hactive'] at hfix
        exact ⟨⟨b, by simp [B, Fixed, hi, hfix]⟩, hb'⟩)
  let bBudget (p : ElementarySwapPosition (Fin 6)) : ℕ := if p.val.1 = 0 then 2 else 4
  have hfixed : Nat.card Fixed ≤ 4 := card_fixed_automorphism_order_eight_le hN α hα
  have hB (p : ElementarySwapPosition (Fin 6)) : Nat.card (B p) ≤ bBudget p := by
    by_cases hp : p.val.1 = 0
    · simpa only [B, bBudget, ite_eq_left hp] using card_activeSwapRepresentatives_le hN hN2 α hα hα2
    · simpa only [B, bBudget, ite_eq_right hp] using hfixed
  exact hchart.trans ((Nat.mul_le_mul
    (prod_le_prod fun _ _ => hfixed) (prod_le_prod fun p _ => hB p)).trans (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.gWith_normalized_elementary_single_active_six_lifts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normalized_elementary_single_active_six_lifts_le

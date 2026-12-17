module

public import Erdos1160.CoupledNormalizedActiveExtension
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.CoupledNormalizedActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension

/-!
# Counting normalized data with one active lift

Each passive lift contributes a square and a normalized swap with the
active lift. Counting those values together preserves the norm bound.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

private theorem exists_normalized_active_lifts {N E Q : Type} [CommGroup N] [Group E]
    [CommGroup Q] (d : ℕ) (S : GroupExtension N E Q) (x : Fin (d + 1) → E) (α : MulAut N)
    (hα2 : α ^ 2 = 1) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hactive : S.conjAct (x 0) = α) (hpassive : ∀ i ≠ 0, S.conjAct (x i) = 1) :
    ∃ y : Fin (d + 1) → E, Function.Bijective (elementaryExtensionWord S y) ∧
      y 0 = x 0 ∧ (∀ i ≠ 0, S.conjAct (y i) = 1) ∧
      ∀ i ≠ 0, ∃ b : activeSwapRepresentatives α hα2,
        y i * y 0 = S.inl b * (y 0 * y i) := by
  have hk : x 0 ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x 0 ^ 2) = 1
    rw [map_pow, hQ]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  have hsw (i : Fin (d + 1)) (hi : i ≠ 0) : ∃ c : N, ∃ b : activeSwapRepresentatives α hα2,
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
  let y (i : Fin (d + 1)) := if hi : i = 0 then x 0 else S.inl (c i hi) * x i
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

/-- The swap positions between passive lifts in a chart with one active lift. -/
abbrev SingleActivePassiveSwapPosition (d : ℕ) :=
  {p : ElementarySwapPosition (Fin (d + 1)) // p.val.1 ≠ 0}

private def singleActiveSwapPosition {d : ℕ} (i : Fin d) : ElementarySwapPosition (Fin (d + 1)) :=
  ⟨(0, i.succ), Fin.succ_pos _⟩

private theorem gWith_coupled_restricted_active_lifts_le {N Q : Type} [CommGroup N] [CommGroup Q]
    [Finite N] (P : FiniteGrp.{0} → Prop) (n d f p : ℕ) (α : MulAut N) (R : Set N)
    (hfixed : Nat.card {z : N // α z = z} ≤ f) (hpair : Nat.card (RestrictedActivePair α R) ≤ p)
    (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin (d + 1) → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ (∀ i ≠ 0, S.conjAct (x i) = 1) ∧
        ∀ i ≠ 0, ∃ b : R, x i * x 0 = S.inl b * (x 0 * x i)) :
    gWith P n ≤ f * (p ^ d * f ^ Nat.card (SingleActivePassiveSwapPosition d)) := by
  classical
  let C := classesWith P n
  let : Finite C := (classesWith_finite P n).to_subtype
  let Fixed := {z : N // α z = z}
  let Pair := RestrictedActivePair α R
  let Code := Fixed × (Fin d → Pair) × ((SingleActivePassiveSwapPosition d) → Fixed)
  have hrep (c : C) : ∃ E : FiniteGrp.{0}, Nat.card E = n ∧ P E ∧ cls E = c.val := by
    obtain ⟨E, ⟨hE, hPE⟩, hcls⟩ := c.property
    exact ⟨E, hE, hPE, hcls⟩
  choose E hE hPE hcls using hrep
  choose S x hbij hactive hpassive hactiveR using fun c => hP (E c) (hE c) (hPE c)
  have hsquare (c : C) (i : Fin (d + 1)) : ∃ a : N, x c i ^ 2 = (S c).inl a := by
    have hk : x c i ^ 2 ∈ (S c).rightHom.ker := by
      change (S c).rightHom (x c i ^ 2) = 1
      rw [map_pow, hQ]
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp ((S c).range_inl_eq_ker_rightHom ▸ hk)
    exact ⟨a, ha.symm⟩
  have hswap (c : C) (p : ElementarySwapPosition (Fin (d + 1))) :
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
  have hbR (c : C) (i : Fin d) : b c (singleActiveSwapPosition i) ∈ R := by
    obtain ⟨v, hv⟩ := hactiveR c i.succ (Fin.succ_ne_zero _)
    have heq : b c (singleActiveSwapPosition i) = v :=
      (S c).inl_injective (mul_right_cancel ((hb c (singleActiveSwapPosition i)).symm.trans hv))
    exact heq.symm ▸ v.property
  let code (c : C) : Code :=
    (⟨a c 0, by
      have h := fixed_square_of_active_lift (S c) (x c 0) (a c 0) (ha c 0)
      rwa [hactive c] at h⟩,
     fun i => ⟨⟨(a c i.succ, b c (singleActiveSwapPosition i)),
      activePairRelation_of_lifts (S c) (x c 0) (x c i.succ) α (hactive c)
        (hpassive c i.succ (Fin.succ_ne_zero _)) _ _ (ha c i.succ) (hb c (singleActiveSwapPosition i))⟩, hbR c i⟩,
     fun p => ⟨b c p.val, by
      have hj : p.val.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.val.property)
      have h := fixed_swap_of_passive_lifts (S c) (x c 0) (x c p.val.val.1) (x c p.val.val.2)
        (hpassive c _ p.property) (hpassive c _ hj) (b c p.val) (hb c p.val)
      rwa [hactive c] at h⟩)
  have hinj : Function.Injective code := by
    intro c c' h
    have ha' (i : Fin (d + 1)) : a c i = a c' i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact congrArg (fun d : Code => d.1.val) h
      · exact congrArg (fun d : Code => (d.2.1 j).val.val.1) h
    have hb' (p : ElementarySwapPosition (Fin (d + 1))) : b c p = b c' p := by
      by_cases hp : p.val.1 = 0
      · have hpos : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
        let j := p.val.2.pred hpos
        have heq : p = singleActiveSwapPosition j := by
          apply Subtype.ext
          exact Prod.ext hp (Fin.succ_pred p.val.2 hpos).symm
        rw [heq]
        exact congrArg (fun d : Code => (d.2.1 j).val.val.2) h
      · exact congrArg (fun d : Code => (d.2.2 ⟨p, hp⟩).val) h
    have hact (i : Fin (d + 1)) : (S c).conjAct (x c i) = (S c').conjAct (x c' i) := by
      by_cases hi : i = 0
      · subst i; rw [hactive, hactive]
      · rw [hpassive c i hi, hpassive c' i hi]
    have he := mulEquiv_of_same_elementary_lifts (S c) (S c') (x c) (x c') hact
      (fun i => ⟨a c i, ha c i, by simpa only [ha' i] using ha c' i⟩)
      (fun i j hij => by
        let p : ElementarySwapPosition (Fin (d + 1)) := ⟨(i, j), hij⟩
        exact ⟨b c p, hb c p, by simpa only [hb' p] using hb c' p⟩)
      (hbij c) (hbij c')
    exact Subtype.ext ((hcls c).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls c')))
  change Nat.card C ≤ _
  refine (Nat.card_le_card_of_injective code hinj).trans ?_
  change Nat.card (Fixed × (Fin d → Pair) × ((SingleActivePassiveSwapPosition d) → Fixed)) ≤ _
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin]
  exact Nat.mul_le_mul hfixed (Nat.mul_le_mul (Nat.pow_le_pow_left hpair _)
    (Nat.pow_le_pow_left hfixed _))

private theorem gWith_coupled_normalized_active_lifts_le {N Q : Type}
    [CommGroup N] [CommGroup Q] [Finite N] (P : FiniteGrp.{0} → Prop) (n d f r : ℕ)
    (α : MulAut N) (hα2 : α ^ 2 = 1)
    (hf : Nat.card {z : N // α z = z} ≤ f)
    (hr : Nat.card (activeSwapRepresentatives α hα2) ≤ r) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin (d + 1) → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1) :
    gWith P n ≤ f * ((r * f) ^ d * f ^ Nat.card (SingleActivePassiveSwapPosition d)) := by
  let R := activeSwapRepresentatives α hα2
  have hpair := (card_restrictedActivePair_le α R).trans (Nat.mul_le_mul hr hf)
  apply gWith_coupled_restricted_active_lifts_le P n d f (r * f) α R hf hpair hQ
  intro E hE hPE
  obtain ⟨S, x, hbij, hactive, hpassive⟩ := hP E hE hPE
  obtain ⟨y, hbij', h0, hpassive', hsw⟩ :=
    exists_normalized_active_lifts d S x α hα2 hQ hbij hactive hpassive
  exact ⟨S, y, hbij', h0 ▸ hactive, hpassive', hsw⟩

/-- The norm kernel controls the number of active swap representatives.
There is one coupled pair for each passive lift and one fixed coefficient
for each swap between passive lifts. -/
theorem gWith_coupled_active_lifts_le_of_norm_bound {N Q : Type}
    [CommGroup N] [CommGroup Q] [Finite N] (P : FiniteGrp.{0} → Prop) (n d f r : ℕ)
    (α : MulAut N) (hα : α ≠ 1) (hα2 : α ^ 2 = 1)
    (hf : Nat.card {z : N // α z = z} ≤ f)
    (hker : Nat.card {b : N // b * α b = 1} ≤ 2 * r) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin (d + 1) → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1) :
    gWith P n ≤ f * ((r * f) ^ d * f ^ Nat.card (SingleActivePassiveSwapPosition d)) := by
  have hr := card_activeSwapRepresentatives_of_norm_ker_le α hα hα2 r hker
  exact gWith_coupled_normalized_active_lifts_le P n d f r α hα2 hf hr hQ hP

/-- At most two fixed elements leave at most two active swap representatives
over an abelian kernel of order eight. -/
theorem gWith_coupled_active_lifts_le_of_small_fixed {N Q : Type}
    [CommGroup N] [CommGroup Q] [Finite N] (P : FiniteGrp.{0} → Prop) (n d : ℕ)
    (hN : Nat.card N = 8) (α : MulAut N) (hα2 : α ^ 2 = 1)
    (hf : Nat.card {z : N // α z = z} ≤ 2) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin (d + 1) → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1) :
    gWith P n ≤ 2 * (4 ^ d * 2 ^ Nat.card (SingleActivePassiveSwapPosition d)) := by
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
  exact gWith_coupled_normalized_active_lifts_le P n d 2 2 α hα2 hf hr hQ hP

end Erdos1160

/-- info: 'Erdos1160.gWith_coupled_active_lifts_le_of_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_coupled_active_lifts_le_of_norm_bound

/-- info: 'Erdos1160.gWith_coupled_active_lifts_le_of_small_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_coupled_active_lifts_le_of_small_fixed

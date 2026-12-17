module

public import Erdos1160.RankFiveMixedSixteenActionRange
public import Erdos1160.TwoActiveMixedAbelianExtension
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.CoupledNormalizedActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.Order1536RankSixMixedAbelianActionRange
import all Erdos1160.TwoActiveMixedAbelianExtension
public import Erdos1160.ElementaryExtensionChartCount
import Erdos1160.FrattiniQuotientStructure

/-!
# Five-generator charts for the mixed Frattini subgroup of order eight

The same norm and swap restrictions apply to five binary quotient lifts.
A one-dimensional action has four passive lifts. A two-dimensional action
has three passive lifts.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

local instance mixedFiveChartFintype : Fintype MixedAbelianKernelEight :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 2))
local instance mixedFiveChartDecidableEq : DecidableEq MixedAbelianKernelEight :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

private theorem exists_rank_five_normalized_elementary_lifts {N E Q : Type} [CommGroup N] [Group E]
    [CommGroup Q] (S : GroupExtension N E Q) (x : Fin 5 → E) (α : MulAut N)
    (hα2 : α ^ 2 = 1) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hactive : S.conjAct (x 0) = α) (hpassive : ∀ i ≠ 0, S.conjAct (x i) = 1) :
    ∃ y : Fin 5 → E, Function.Bijective (elementaryExtensionWord S y) ∧
      y 0 = x 0 ∧ (∀ i ≠ 0, S.conjAct (y i) = 1) ∧
      (∀ i ≠ 0, ∃ b : activeSwapRepresentatives α hα2,
        y i * y 0 = S.inl b * (y 0 * y i)) ∧
      ∀ i, S.rightHom (y i) = S.rightHom (x i) := by
  have hk : x 0 ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x 0 ^ 2) = 1
    rw [map_pow, hQ]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  have hsw (i : Fin 5) (hi : i ≠ 0) : ∃ c : N, ∃ b : activeSwapRepresentatives α hα2,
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
  let y (i : Fin 5) := if hi : i = 0 then x 0 else S.inl (c i hi) * x i
  have h0 : y 0 = x 0 := by simp [y]
  have hproj (i : Fin 5) : S.rightHom (y i) = S.rightHom (x i) := by
    by_cases hi : i = 0
    · subst i
      rw [h0]
    · simp [y, hi, S.rightHom_inl]
  refine ⟨y, elementaryExtensionWord_bijective_congr S x y hproj hbij, h0, ?_, ?_, hproj⟩
  · intro i hi
    have htrivial (c : N) : S.conjAct (S.inl c) = 1 := by
      ext z
      apply S.inl_injective
      rw [S.inl_conjAct_comm, MulAut.one_apply, ← map_mul, ← map_inv, ← map_mul,
        mul_comm c z, mul_inv_cancel_right]
    simp only [y, dite_eq_right hi, map_mul, htrivial, hpassive i hi, one_mul]
  · intro i hi
    exact ⟨b i hi, by simpa only [h0, y, dite_eq_right hi] using hb i hi⟩

private abbrev FivePassiveSwapPosition :=
  {p : ElementarySwapPosition (Fin 5) // p.val.1 ≠ 0}

private def fiveActiveSwapPosition (i : Fin 4) : ElementarySwapPosition (Fin 5) :=
  ⟨(0, i.succ), Fin.succ_pos _⟩

private abbrev RestrictedActiveFiveData {N : Type} [CommGroup N] (α : MulAut N) (R : Set N) :=
  {z : N // α z = z} × (Fin 4 → RestrictedActivePair α R) ×
    (FivePassiveSwapPosition → {z : N // α z = z})

private def restrictedActiveFiveSquare {N : Type} [CommGroup N] {α : MulAut N} {R : Set N}
    (d : RestrictedActiveFiveData α R) (i : Fin 5) : N :=
  Fin.cases d.1.val (fun j => (d.2.1 j).val.val.1) i

private def restrictedActiveFiveSwap {N : Type} [CommGroup N] {α : MulAut N} {R : Set N}
    (d : RestrictedActiveFiveData α R) (p : ElementarySwapPosition (Fin 5)) : N :=
  if h : p.val.1 = 0 then
    (d.2.1 (p.val.2.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)))).val.val.2
  else (d.2.2 ⟨p, h⟩).val

private theorem exists_restricted_active_five_data {N E Q : Type} [CommGroup N] [Group E] [CommGroup Q]
    (S : GroupExtension N E Q) (x : Fin 5 → E) (α : MulAut N) (R : Set N)
    (hQ : ∀ q : Q, q ^ 2 = 1)
    (hactive : S.conjAct (x 0) = α) (hpassive : ∀ i ≠ 0, S.conjAct (x i) = 1)
    (hactiveR : ∀ i ≠ 0, ∃ b : R, x i * x 0 = S.inl b * (x 0 * x i)) :
    ∃ d : RestrictedActiveFiveData α R,
      (∀ i, x i ^ 2 = S.inl (restrictedActiveFiveSquare d i)) ∧
      ∀ p : ElementarySwapPosition (Fin 5),
        x p.val.2 * x p.val.1 = S.inl (restrictedActiveFiveSwap d p) * (x p.val.1 * x p.val.2) := by
  classical
  have hsquare (i : Fin 5) : ∃ a : N, x i ^ 2 = S.inl a := by
    have hk : x i ^ 2 ∈ S.rightHom.ker := by
      change S.rightHom (x i ^ 2) = 1
      rw [map_pow, hQ]
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
    exact ⟨a, ha.symm⟩
  have hswap (p : ElementarySwapPosition (Fin 5)) :
      ∃ b : N, x p.val.2 * x p.val.1 = S.inl b * (x p.val.1 * x p.val.2) := by
    let y := x p.val.1
    let z := x p.val.2
    have hk : z * y * (y * z)⁻¹ ∈ S.rightHom.ker := by
      change S.rightHom (z * y * (y * z)⁻¹) = 1
      simp only [map_mul, map_inv]
      rw [mul_comm (S.rightHom z) (S.rightHom y), mul_inv_cancel]
    obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
    exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩
  choose a ha using hsquare
  choose b hb using hswap
  have hbR (i : Fin 4) : b (fiveActiveSwapPosition i) ∈ R := by
    obtain ⟨v, hv⟩ := hactiveR i.succ (Fin.succ_ne_zero _)
    have heq : b (fiveActiveSwapPosition i) = v :=
      S.inl_injective (mul_right_cancel ((hb (fiveActiveSwapPosition i)).symm.trans hv))
    exact heq.symm ▸ v.property
  let d : RestrictedActiveFiveData α R :=
    (⟨a 0, by
      have h := fixed_square_of_active_lift S (x 0) (a 0) (ha 0)
      rwa [hactive] at h⟩,
     fun i => ⟨⟨(a i.succ, b (fiveActiveSwapPosition i)),
      activePairRelation_of_lifts S (x 0) (x i.succ) α hactive
        (hpassive i.succ (Fin.succ_ne_zero _)) _ _ (ha i.succ) (hb (fiveActiveSwapPosition i))⟩, hbR i⟩,
     fun p => ⟨b p.val, by
      have hj : p.val.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.val.property)
      have h := fixed_swap_of_passive_lifts S (x 0) (x p.val.val.1) (x p.val.val.2)
        (hpassive _ p.property) (hpassive _ hj) (b p.val) (hb p.val)
      rwa [hactive] at h⟩)
  refine ⟨d, fun i => Fin.cases (ha 0) (fun j => ha j.succ) i, fun p => ?_⟩
  by_cases hp : p.val.1 = 0
  · have hpos : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
    let j := p.val.2.pred hpos
    have heq : p = fiveActiveSwapPosition j := by
      apply Subtype.ext
      exact Prod.ext hp (Fin.succ_pred p.val.2 hpos).symm
    rw [heq]
    simpa only [restrictedActiveFiveSwap, fiveActiveSwapPosition, dite_eq_left rfl, Fin.pred_succ, d]
      using hb (fiveActiveSwapPosition j)
  · simpa only [restrictedActiveFiveSwap, dite_eq_right hp] using hb p

private theorem card_restrictedActiveFiveData_le {N : Type} [CommGroup N] [Finite N]
    (α : MulAut N) (R : Set N) (f p : ℕ)
    (hfixed : Nat.card {z : N // α z = z} ≤ f) (hpair : Nat.card (RestrictedActivePair α R) ≤ p) :
    Nat.card (RestrictedActiveFiveData α R) ≤ f * (p ^ 4 * f ^ 6) := by
  classical
  unfold RestrictedActiveFiveData
  have hslots : Nat.card FivePassiveSwapPosition = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, hslots]
  exact Nat.mul_le_mul hfixed (Nat.mul_le_mul (Nat.pow_le_pow_left hpair _)
    (Nat.pow_le_pow_left hfixed _))

private theorem gWith_coupled_restricted_active_five_lifts_le {N Q : Type} [CommGroup N] [CommGroup Q]
    [Finite N] (P : FiniteGrp.{0} → Prop) (n f p : ℕ) (α : MulAut N) (R : Set N)
    (hfixed : Nat.card {z : N // α z = z} ≤ f) (hpair : Nat.card (RestrictedActivePair α R) ≤ p)
    (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 5 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ (∀ i ≠ 0, S.conjAct (x i) = 1) ∧
        ∀ i ≠ 0, ∃ b : R, x i * x 0 = S.inl b * (x 0 * x i)) :
    gWith P n ≤ f * (p ^ 4 * f ^ 6) := by
  classical
  let C := classesWith P n
  let : Finite C := (classesWith_finite P n).to_subtype
  have hrep (c : C) : ∃ E : FiniteGrp.{0}, Nat.card E = n ∧ P E ∧ cls E = c.val := by
    obtain ⟨E, ⟨hE, hPE⟩, hcls⟩ := c.property
    exact ⟨E, hE, hPE, hcls⟩
  choose E hE hPE hcls using hrep
  choose S x hbij hactive hpassive hactiveR using fun c => hP (E c) (hE c) (hPE c)
  choose code hsq hswap using fun c =>
    exists_restricted_active_five_data (S c) (x c) α R hQ (hactive c) (hpassive c) (hactiveR c)
  have hinj : Function.Injective code := by
    intro c c' h
    have hact (i : Fin 5) : (S c).conjAct (x c i) = (S c').conjAct (x c' i) := by
      by_cases hi : i = 0
      · subst i
        rw [hactive, hactive]
      · rw [hpassive c i hi, hpassive c' i hi]
    have he := mulEquiv_of_same_elementary_lifts (S c) (S c') (x c) (x c') hact
      (fun i => ⟨restrictedActiveFiveSquare (code c) i, hsq c i, by rw [h]; exact hsq c' i⟩)
      (fun i j hij => by
        let p₀ : ElementarySwapPosition (Fin 5) := ⟨(i, j), hij⟩
        exact ⟨restrictedActiveFiveSwap (code c) p₀, hswap c p₀, by rw [h]; exact hswap c' p₀⟩)
      (hbij c) (hbij c')
    exact Subtype.ext ((hcls c).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls c')))
  change Nat.card C ≤ _
  exact (Nat.card_le_card_of_injective code hinj).trans
    (card_restrictedActiveFiveData_le α R f p hfixed hpair)

/-- The norm quotient bounds the five-generator chart over any abelian order-eight kernel. -/
private theorem gWith_coupled_normalized_active_five_lifts_le {N Q : Type}
    [CommGroup N] [CommGroup Q] [Finite N] (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hN : Nat.card N = 8) (α : MulAut N) (hα : α ≠ 1) (hα2 : α ^ 2 = 1)
    (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 5 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1)
    (r : ℕ) (hker : Nat.card (activeNorm α).ker ≤ 2 * r) :
    gWith P n ≤ 4 * ((4 * r) ^ 4 * 4 ^ 6) := by
  have hf := card_fixed_automorphism_order_eight_le hN α hα
  have hr := card_activeSwapRepresentatives_of_norm_ker_le α hα hα2 r hker
  have hp := (card_restrictedActivePair_le α (activeSwapRepresentatives α hα2)).trans
    ((Nat.mul_le_mul hr hf).trans_eq (mul_comm r 4))
  apply gWith_coupled_restricted_active_five_lifts_le P n 4 (4 * r) α
    (activeSwapRepresentatives α hα2) hf hp hQ
  intro E hE hPE
  obtain ⟨S, x, hbij, hactive, hpassive⟩ := hP E hE hPE
  obtain ⟨y, hbij', h0, hpassive', hsw, _⟩ :=
    exists_rank_five_normalized_elementary_lifts S x α hα2 hQ hbij hactive hpassive
  exact ⟨S, y, hbij', h0 ▸ hactive, hpassive', hsw⟩

private theorem mixedAbelianEight_rank_five_lift_square {P : Type*} [Group P]
    (S : GroupExtension MixedAbelianKernelEight P RankFiveMixedBinaryQuotient) (y : P) :
    ∃ a : MixedAbelianKernelEight, y ^ 2 = S.inl a := by
  have hy : y ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (rankFiveMixedBinaryQuotient_square (S.rightHom y)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hy)
  exact ⟨a, ha.symm⟩

private theorem mixedAbelianEight_rank_five_swap {P : Type*} [Group P]
    (S : GroupExtension MixedAbelianKernelEight P RankFiveMixedBinaryQuotient) (x y : P) :
    ∃ b : MixedAbelianKernelEight, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem mixedAbelianEight_rank_five_no_odd_to_second {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelEight P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (x : P) (j : Fin 8) (hj : j = 1 ∨ j = 5) :
    S.conjAct x ≠ mixedAbelianEightAut j := by
  intro hx
  let K := mixedAbelianEightParity.ker.map S.inl
  let : K.Normal := ⟨fun _ hz y => by
    obtain ⟨b, hb, rfl⟩ := hz
    obtain ⟨i, hi⟩ := mixedAbelianEightAut_surjective (S.conjAct y)
    rw [← S.inl_conjAct_comm]
    apply Subgroup.mem_map_of_mem
    change mixedAbelianEightParity b = 1 at hb
    change mixedAbelianEightParity (S.conjAct y b) = 1
    rw [← hi]
    exact (mixedAbelianEightParity_mul_unit i b).trans hb⟩
  have hsquare (y : P) : y ^ 2 ∈ K := by
    obtain ⟨a, ha⟩ := mixedAbelianEight_rank_five_lift_square S y
    rw [ha]
    apply Subgroup.mem_map_of_mem
    rw [MonoidHom.mem_ker]
    by_cases ht : S.conjAct y = 1
    · obtain ⟨b, hb⟩ := mixedAbelianEight_rank_five_swap S x y
      have hpair := activePairRelation_of_lifts S x y _ hx ht a b ha hb
      exact mixedAbelianEight_active_pair_even j a b hj hpair
    · obtain ⟨i, hi⟩ := mixedAbelianEightAut_surjective (S.conjAct y)
      have hi₀ : i ≠ 0 := fun h => ht (hi.symm.trans (h.symm ▸ mixedAbelianEightAut_zero))
      have h2 : (S.conjAct y) ^ 2 = 1 := by
        rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
          ← map_pow, rankFiveMixedBinaryQuotient_square, map_one]
      have h2' (z : MixedAbelianKernelEight) : mixedAbelianMap i (mixedAbelianMap i z) = z :=
        congrArg (fun e : MulAut MixedAbelianKernelEight => e z) (hi ▸ h2)
      have hcomm : Commute (S.conjAct y) (S.conjAct x) := by
        simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
        exact (Commute.all _ _).map S.quotientActionOfCommKernel
      rw [← hi, hx] at hcomm
      have hc' (z : MixedAbelianKernelEight) :
          mixedAbelianMap i (mixedAbelianMap j z) = mixedAbelianMap j (mixedAbelianMap i z) :=
        congrArg (fun e : MulAut MixedAbelianKernelEight => e z) hcomm.eq
      have hfix := fixed_square_of_active_lift S y a ha
      rw [← hi] at hfix
      exact mixedAbelianEight_fixed_by_commuting_involution_even j i a hj hi₀ h2' hc' hfix
  let q := QuotientGroup.mk' K
  have hq (z : P ⧸ K) : z ^ 2 = 1 := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (y ^ 2)).mpr (hsquare y)
  have hinv (z : P ⧸ K) : z⁻¹ = z :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hq z)
  have hcomm (y z : P) : q y * q z = q z * q y := by
    calc
      q y * q z = (q y * q z)⁻¹ := (hinv _).symm
      _ = (q z)⁻¹ * (q y)⁻¹ := mul_inv_rev _ _
      _ = q z * q y := by rw [hinv, hinv]
  have hFrattini := exponentTwoLayer_top_le_ker q hcomm (fun y => hq (q y))
  rw [exponentTwoLayer_top_eq_frattini hp, show q.ker = K from QuotientGroup.ker_mk' K] at hFrattini
  let a : MixedAbelianKernelEight := Multiplicative.ofAdd (1, 0)
  have haΦ : S.inl a ∈ frattini P :=
    hS ▸ S.range_inl_eq_ker_rightHom ▸ ⟨a, rfl⟩
  obtain ⟨b, hb, hba⟩ := hFrattini haΦ
  have he : b = a := S.inl_injective hba
  exact (by decide +kernel : mixedAbelianEightParity a ≠ 1) (he ▸ MonoidHom.mem_ker.mp hb)

/-- The mixed abelian Frattini kernel admits only the four automorphisms
that act trivially on the second coordinate. -/
theorem mixed_abelian_frattini_rank_five_action_indices {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelEight P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (x : P) :
    ∃ i : Fin 8, (i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6) ∧ S.conjAct x = mixedAbelianEightAut i := by
  have h2 : (S.conjAct x) ^ 2 = 1 := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
      ← map_pow, rankFiveMixedBinaryQuotient_square, map_one]
  obtain ⟨i, hi⟩ := mixedAbelianEightAut_surjective (S.conjAct x)
  have h2' (z : MixedAbelianKernelEight) : mixedAbelianMap i (mixedAbelianMap i z) = z :=
    congrArg (fun e : MulAut MixedAbelianKernelEight => e z) (hi ▸ h2)
  have hex : ¬ (i = 1 ∨ i = 5) := fun hj =>
    mixedAbelianEight_rank_five_no_odd_to_second hp S hS x i hj hi.symm
  have htable : ∀ i : Fin 8, ¬ (i = 1 ∨ i = 5) →
      (∀ z, mixedAbelianMap i (mixedAbelianMap i z) = z) →
      i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 := by
    decide +kernel
  exact ⟨i, htable i hex h2', hi.symm⟩

private theorem exists_rank_five_mixed_abelian_normalized_passive_lifts {E : Type*} [Group E]
    (S : GroupExtension MixedKernel E RankFiveMixedBinaryQuotient) (x : Fin 5 → E)
    (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hα : S.conjAct (x 0) = inversion) (hβ : S.conjAct (x 1) = shear)
    (hrest : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → S.conjAct (x i) = 1) :
    ∃ y : Fin 5 → E, Function.Bijective (elementaryExtensionWord S y) ∧
      (∀ i, S.rightHom (y i) = S.rightHom (x i)) ∧
      y 0 = x 0 ∧ y 1 = x 1 ∧ (∀ i : Fin 5, i ≠ 0 → i ≠ 1 → S.conjAct (y i) = 1) ∧
      ∀ i : Fin 5, i ≠ 0 → i ≠ 1 →
        (∃ b : {a : MixedKernel // shortFirst a}, y i * y 0 = S.inl b * (y 0 * y i)) ∧
        (∃ d : {a : MixedKernel // shortFirst a}, y i * y 1 = S.inl d * (y 1 * y i)) := by
  classical
  have hsw (i : Fin 5) : ∃ c : MixedKernel,
      (∃ b : {a : MixedKernel // shortFirst a},
        (S.inl c * x i) * x 0 = S.inl b * (x 0 * (S.inl c * x i))) ∧
      (∃ d : {a : MixedKernel // shortFirst a},
        (S.inl c * x i) * x 1 = S.inl d * (x 1 * (S.inl c * x i))) := by
    obtain ⟨b, hb⟩ := mixedAbelianEight_rank_five_swap S (x 0) (x i)
    obtain ⟨d, hd⟩ := mixedAbelianEight_rank_five_swap S (x 1) (x i)
    obtain ⟨c, hbc, hdc⟩ := mixedAbelian_simultaneous_swap_normalization b d
    exact ⟨c, ⟨⟨_, hbc⟩, change_activeSwap S _ _ inversion hα b c hb⟩,
      ⟨⟨_, hdc⟩, change_activeSwap S _ _ shear hβ d c hd⟩⟩
  choose c hc using hsw
  let y (i : Fin 5) := if i ≠ 0 ∧ i ≠ 1 then S.inl (c i) * x i else x i
  have h0 : y 0 = x 0 := by simp [y]
  have h1 : y 1 = x 1 := by simp [y]
  have hquot (i : Fin 5) : S.rightHom (y i) = S.rightHom (x i) := by
    by_cases hi : i ≠ 0 ∧ i ≠ 1 <;> simp [y, hi, S.rightHom_inl]
  refine ⟨y, elementaryExtensionWord_bijective_congr S x y hquot hbij, hquot, h0, h1, ?_, ?_⟩
  · intro i hi0 hi1
    have htrivial : S.conjAct (S.inl (c i)) = 1 := by
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
        S.rightHom_inl, map_one]
    simp only [y, ite_eq_left (And.intro hi0 hi1), map_mul, htrivial, hrest i hi0 hi1, one_mul]
  · intro i hi0 hi1
    simpa only [h0, h1, y, ite_eq_left (And.intro hi0 hi1)] using hc i

/-- The kernel action in the ordered inversion and shear chart. -/
def rankFiveMixedTwoActiveDataAction (i : Fin 5) : MulAut MixedAbelianKernelEight :=
  if i = 0 then mixedAbelianEightAut 4 else if i = 1 then mixedAbelianEightAut 2 else 1

/-- The square values allowed by the ordered inversion and shear chart. -/
def rankFiveMixedTwoActiveSquare (i : Fin 5) : Set MixedAbelianKernelEight :=
  if i = 0 then {z | mixedAbelianEightAut 4 z = z} else if i = 1 then {z | mixedAbelianEightAut 2 z = z} else Set.univ

/-- The swap values allowed by the ordered inversion and shear chart. -/
def rankFiveMixedTwoActiveSwap (p : ElementarySwapPosition (Fin 5)) : Set MixedAbelianKernelEight :=
  if p.val.1 = 0 then
    if p.val.2 = 1 then Set.univ else {z | z.toAdd.1.val < 2}
  else if p.val.1 = 1 then {z | z.toAdd.1.val < 2 ∧ z * mixedAbelianEightAut 2 z = 1}
  else {z | mixedAbelianEightAut 4 z = z ∧ mixedAbelianEightAut 2 z = z}

/-- Kernel changes to the passive lifts give the allowed square and swap
values and preserve the quotient value of each lift. -/
theorem exists_rank_five_mixed_two_active_chart_data {E : Type*} [Group E]
    (S : GroupExtension MixedAbelianKernelEight E RankFiveMixedBinaryQuotient) (x : Fin 5 → E)
    (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hα : S.conjAct (x 0) = mixedAbelianEightAut 4) (hβ : S.conjAct (x 1) = mixedAbelianEightAut 2)
    (hrest : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → S.conjAct (x i) = 1) :
    ∃ y : Fin 5 → E, Function.Bijective (elementaryExtensionWord S y) ∧
      (∀ i, S.rightHom (y i) = S.rightHom (x i)) ∧
      (∀ i, S.conjAct (y i) = rankFiveMixedTwoActiveDataAction i) ∧
      (∀ i, ∃ a : rankFiveMixedTwoActiveSquare i, y i ^ 2 = S.inl a) ∧
      ∀ p : ElementarySwapPosition (Fin 5), ∃ b : rankFiveMixedTwoActiveSwap p,
        y p.val.2 * y p.val.1 = S.inl b * (y p.val.1 * y p.val.2) := by
  obtain ⟨y, hbij', hquot, hy0, hy1, hrest', hsw⟩ :=
    exists_rank_five_mixed_abelian_normalized_passive_lifts S x hbij hα hβ hrest
  have hα' : S.conjAct (y 0) = inversion := hy0 ▸ hα
  have hβ' : S.conjAct (y 1) = shear := hy1 ▸ hβ
  choose a ha using fun i => mixedAbelianEight_rank_five_lift_square S (y i)
  refine ⟨y, hbij', hquot, fun i => ?_, fun i => ?_, fun p => ?_⟩
  · by_cases hi : i = 0
    · subst i; simpa [rankFiveMixedTwoActiveDataAction] using hα'
    · by_cases hi' : i = 1
      · subst i; simpa [rankFiveMixedTwoActiveDataAction] using hβ'
      · simpa [rankFiveMixedTwoActiveDataAction, hi, hi'] using hrest' i hi hi'
  · have hf := fixed_square_of_active_lift S (y i) (a i) (ha i)
    by_cases hi : i = 0
    · subst i
      rw [hα'] at hf
      exact ⟨⟨a 0, by simp [rankFiveMixedTwoActiveSquare, hf]⟩, ha 0⟩
    · by_cases hi' : i = 1
      · subst i
        rw [hβ'] at hf
        exact ⟨⟨a 1, by simp [rankFiveMixedTwoActiveSquare, hf]⟩, ha 1⟩
      · exact ⟨⟨a i, by simp [rankFiveMixedTwoActiveSquare, hi, hi']⟩, ha i⟩
  · have hj0 : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
    by_cases hi : p.val.1 = 0
    · by_cases hj : p.val.2 = 1
      · obtain ⟨b, hb⟩ := mixedAbelianEight_rank_five_swap S (y p.val.1) (y p.val.2)
        exact ⟨⟨b, by simp [rankFiveMixedTwoActiveSwap, hi, hj]⟩, hb⟩
      · obtain ⟨b, hb⟩ := (hsw p.val.2 hj0 hj).1
        have hshort : b.val.toAdd.1.val < 2 := b.property
        exact ⟨⟨b, by simpa only [rankFiveMixedTwoActiveSwap, ite_eq_left hi, ite_eq_right hj,
          Set.mem_ofPred_eq] using hshort⟩, by simpa only [hi] using hb⟩
    · have hj1 : p.val.2 ≠ 1 := by
        intro hj
        have hlt := p.property
        rw [hj] at hlt
        exact hi (by omega)
      by_cases hi' : p.val.1 = 1
      · obtain ⟨b, hb⟩ := (hsw p.val.2 hj0 hj1).2
        have hnorm := activeSwap_mem_norm_ker S (y 1) (y p.val.2) shear hβ'
          (hrest' p.val.2 hj0 hj1) (a 1) b (ha 1) hb
        change b.val * mixedAbelianEightAut 2 b.val = 1 at hnorm
        have hshort : b.val.toAdd.1.val < 2 := b.property
        exact ⟨⟨b, by simpa only [rankFiveMixedTwoActiveSwap, ite_eq_right hi, ite_eq_left hi',
          Set.mem_ofPred_eq] using And.intro hshort hnorm⟩,
          by simpa only [hi'] using hb⟩
      · obtain ⟨b, hb⟩ := mixedAbelianEight_rank_five_swap S (y p.val.1) (y p.val.2)
        have hA := fixed_swap_of_passive_lifts S (y 0) (y p.val.1) (y p.val.2)
          (hrest' _ hi hi') (hrest' _ hj0 hj1) b hb
        have hB := fixed_swap_of_passive_lifts S (y 1) (y p.val.1) (y p.val.2)
          (hrest' _ hi hi') (hrest' _ hj0 hj1) b hb
        rw [hα'] at hA
        rw [hβ'] at hB
        exact ⟨⟨b, by simp [rankFiveMixedTwoActiveSwap, hi, hi', hA, hB]⟩, hb⟩

/-- The five-generator inversion and shear chart has at most twenty-eight
bits of square and swap data. -/
theorem rankFiveMixedTwoActive_data_bound :
    (∏ i : Fin 5, Nat.card (rankFiveMixedTwoActiveSquare i)) *
      (∏ p : ElementarySwapPosition (Fin 5), Nat.card (rankFiveMixedTwoActiveSwap p)) ≤ 2 ^ 28 := by
  let aBudget (i : Fin 5) : ℕ := if i = 0 then 4 else if i = 1 then 4 else 8
  let bBudget (p : ElementarySwapPosition (Fin 5)) : ℕ :=
    if p.val.1 = 0 then if p.val.2 = 1 then 8 else 4 else 2
  have hN : Nat.card MixedAbelianKernelEight = 8 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have hFA : Nat.card {z : MixedAbelianKernelEight | mixedAbelianEightAut 4 z = z} = 4 := mixedAbelianEightInvolutionRep_fixed_card 2
  have hFB : Nat.card {z : MixedAbelianKernelEight | mixedAbelianEightAut 2 z = z} = 4 := mixedAbelianEightInvolutionRep_fixed_card 1
  have hC : Nat.card {z : MixedAbelianKernelEight | mixedAbelianEightAut 4 z = z ∧ mixedAbelianEightAut 2 z = z} = 2 := by
    change Nat.card {z : MixedAbelianKernelEight // mixedAbelianEightAut 4 z = z ∧ mixedAbelianEightAut 2 z = z} = 2
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hS : Nat.card {z : MixedAbelianKernelEight | z.toAdd.1.val < 2} = 4 := by
    change Nat.card {z : MixedAbelianKernelEight // z.toAdd.1.val < 2} = 4
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hSN : Nat.card {z : MixedAbelianKernelEight | z.toAdd.1.val < 2 ∧ z * mixedAbelianEightAut 2 z = 1} = 2 := by
    change Nat.card {z : MixedAbelianKernelEight // z.toAdd.1.val < 2 ∧ z * mixedAbelianEightAut 2 z = 1} = 2
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hU : Nat.card (Set.univ : Set MixedAbelianKernelEight) = 8 := by
    rw [Nat.card_coe_set_eq, Set.ncard_univ, hN]
  have hA (i : Fin 5) : Nat.card (rankFiveMixedTwoActiveSquare i) ≤ aBudget i := by
    by_cases hi : i = 0
    · simpa only [rankFiveMixedTwoActiveSquare, aBudget, ite_eq_left hi] using hFA.le
    · by_cases hi' : i = 1
      · simpa only [rankFiveMixedTwoActiveSquare, aBudget, ite_eq_right hi, ite_eq_left hi'] using hFB.le
      · simpa only [rankFiveMixedTwoActiveSquare, aBudget, ite_eq_right hi, ite_eq_right hi'] using hU.le
  have hB (p : ElementarySwapPosition (Fin 5)) : Nat.card (rankFiveMixedTwoActiveSwap p) ≤ bBudget p := by
    by_cases hi : p.val.1 = 0
    · by_cases hj : p.val.2 = 1
      · simpa only [rankFiveMixedTwoActiveSwap, bBudget, ite_eq_left hi, ite_eq_left hj] using hU.le
      · simpa only [rankFiveMixedTwoActiveSwap, bBudget, ite_eq_left hi, ite_eq_right hj] using hS.le
    · by_cases hi' : p.val.1 = 1
      · simpa only [rankFiveMixedTwoActiveSwap, bBudget, ite_eq_right hi, ite_eq_left hi'] using hSN.le
      · simpa only [rankFiveMixedTwoActiveSwap, bBudget, ite_eq_right hi, ite_eq_right hi'] using hC.le
  exact (Nat.mul_le_mul
    (prod_le_prod fun i _ => hA i) (prod_le_prod fun p _ => hB p)).trans (by decide +kernel)

/-- A fixed inversion and shear marking gives at most twenty-eight bits
of extension data over the mixed abelian kernel. -/
theorem gWith_normalized_mixed_abelian_two_active_five_lifts_le
    (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension MixedAbelianKernelEight E RankFiveMixedBinaryQuotient) (x : Fin 5 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = mixedAbelianEightAut 4 ∧ S.conjAct (x 1) = mixedAbelianEightAut 2 ∧
        ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → S.conjAct (x i) = 1) :
    gWith P n ≤ 2 ^ 28 := by
  exact (gWith_elementary_extension_chart_le P n rankFiveMixedTwoActiveDataAction
    rankFiveMixedTwoActiveSquare rankFiveMixedTwoActiveSwap (by
      intro E hE hPE
      obtain ⟨S, x, hbij, hα, hβ, hrest⟩ := hP E hE hPE
      obtain ⟨y, hbij', _, hact, hsq, hsw⟩ :=
        exists_rank_five_mixed_two_active_chart_data S x hbij hα hβ hrest
      exact ⟨S, y, hbij', hact, hsq, hsw⟩)).trans rankFiveMixedTwoActive_data_bound

/-- info: '_private.Erdos1160.RankFiveMixedAbelianCharts.0.Erdos1160.gWith_coupled_normalized_active_five_lifts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_coupled_normalized_active_five_lifts_le

/-- info: 'Erdos1160.mixed_abelian_frattini_rank_five_action_indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_abelian_frattini_rank_five_action_indices

/-- info: 'Erdos1160.gWith_normalized_mixed_abelian_two_active_five_lifts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normalized_mixed_abelian_two_active_five_lifts_le

end Erdos1160

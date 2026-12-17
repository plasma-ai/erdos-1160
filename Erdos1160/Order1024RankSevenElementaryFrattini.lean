module

public import Erdos1160.ElementaryFrattiniCubicAction
public import Erdos1160.BinaryActionFour
public import Erdos1160.ElementaryEightTwoActiveRepresentatives
public import Erdos1160.TwoActiveElementaryExtension
import all Erdos1160.CommonFixedFrattiniChart
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.Order1536RankSixElementaryCyclic
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Noncentral elementary Frattini subgroups at rank seven

At order 1024, the elementary Frattini subgroup of a rank-seven group
has order eight. An action with one active lift would force the common
fixed subgroup to be the entire Frattini subgroup. The two active lifts
case is counted by normalized squares and swaps.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

private theorem rank_seven_elementary_frattini_extension (P : FiniteGrp.{0})
    (hp : IsPGroup 2 P) (hr : Group.rank P = 7) (u : frattini P ≃* ElementaryKernelEight) :
    ∃ S : GroupExtension ElementaryKernelEight P RankSevenBinaryQuotient,
      S.rightHom.ker = frattini P := by
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankSevenBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 7 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  refine ⟨S, ?_⟩
  change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = frattini P
  rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']

private theorem rank_seven_elementary_centralizer_index_ne_two (P : FiniteGrp.{0})
    (hp : IsPGroup 2 P) (hr : Group.rank P = 7) (u : frattini P ≃* ElementaryKernelEight) :
    (centralizer (frattini P : Set P)).index ≠ 2 := by
  intro hi
  obtain ⟨S, hker⟩ := rank_seven_elementary_frattini_extension P hp hr u
  let φ := S.quotientActionOfCommKernel
  have hFr : S.inl.range = frattini P := S.range_inl_eq_ker_rightHom.trans hker
  have hφ : Nat.card φ.range = 2 := by
    change Nat.card S.quotientActionOfCommKernel.range = 2
    rw [card_extension_commKernel_action_range, hFr]
    exact hi
  obtain ⟨w, α, hα, _, hfirst, hrest⟩ := exists_single_active_binary_action 6 φ hφ
  choose x hx using fun i : Fin 7 => S.rightHom_surjective (w (rankSevenVector i))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 7) : T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
    change w.symm (S.rightHom (x i)) = rankSevenVector i
    rw [hx i, w.symm_apply_apply]
  have hact (i : Fin 7) : T.conjAct (x i) = φ (w (rankSevenVector i)) := by
    rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp]
    change φ (S.rightHom (x i)) = _
    rw [hx i]
  have h₀ : T.conjAct (x 0) = α := (hact 0).trans hfirst
  let W : Subgroup ElementaryKernelEight := α.toMonoidHom.eqLocus (MonoidHom.id _)
  have hfix (i : Fin 7) : T.conjAct (x i) = 1 ∨
      ∀ z : ElementaryKernelEight, z ∈ W ↔ T.conjAct (x i) z = z := by
    by_cases hi : i = 0
    · subst i
      right
      intro z
      rw [h₀]
      exact Iff.rfl
    · exact Or.inl ((hact i).trans (hrest i hi))
  have htop := common_fixed_subgroup_eq_top_of_frattini_chart T x W hp hFr
    elementaryKernelEight_square rankSevenBinaryQuotient_square
    (elementaryExtensionWord_bijective_of_binary_lifts T x hT) hfix
    ⟨0, fun ht => hα (h₀.symm.trans ht)⟩
  apply hα
  apply MulEquiv.ext
  intro z
  have hz : z ∈ W := htop ▸ mem_top z
  exact hz

private theorem exists_normalized_rank_seven_two_active_lifts {N E Q : Type}
    [CommGroup N] [Group E] [CommGroup Q] (S : GroupExtension N E Q)
    (x : Fin 7 → E) (α : MulAut N) (hα2 : α ^ 2 = 1)
    (hQ : ∀ q : Q, q ^ 2 = 1)
    (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hactive : S.conjAct (x 0) = α)
    (hpassive : ∀ i : Fin 7, i ≠ 0 → i ≠ 1 → S.conjAct (x i) = 1) :
    ∃ y : Fin 7 → E, Function.Bijective (elementaryExtensionWord S y) ∧
      y 0 = x 0 ∧ y 1 = x 1 ∧ (∀ i : Fin 7, i ≠ 0 → i ≠ 1 → S.conjAct (y i) = 1) ∧
      ∀ i : Fin 7, i ≠ 0 → i ≠ 1 → ∃ b : activeSwapRepresentatives α hα2,
        y i * y 0 = S.inl b * (y 0 * y i) := by
  classical
  have hk : x 0 ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x 0 ^ 2) = 1
    rw [map_pow, hQ]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  have hsw (i : Fin 7) (hi : i ≠ 0 ∧ i ≠ 1) : ∃ c : N, ∃ b : activeSwapRepresentatives α hα2,
      (S.inl c * x i) * x 0 = S.inl b * (x 0 * (S.inl c * x i)) := by
    obtain ⟨b, hb⟩ := chart_swap S (x 0) (x i)
    have hn := activeSwap_mem_norm_ker S (x 0) (x i) α hactive (hpassive i hi.1 hi.2) a b ha.symm hb
    obtain ⟨c, hc⟩ := exists_activeSwapRepresentative α hα2 ⟨b, hn⟩
    exact ⟨c, ⟨c * (α c)⁻¹ * b, hc⟩, change_activeSwap S _ _ α hactive b c hb⟩
  choose c b hb using hsw
  let y (i : Fin 7) := if hi : i ≠ 0 ∧ i ≠ 1 then S.inl (c i hi) * x i else x i
  have h0 : y 0 = x 0 := by simp [y]
  have h1 : y 1 = x 1 := by simp [y]
  refine ⟨y, elementaryExtensionWord_bijective_congr S x y ?_ hbij, h0, h1, ?_, ?_⟩
  · intro i
    by_cases hi : i ≠ 0 ∧ i ≠ 1 <;> simp [y, hi, S.rightHom_inl]
  · intro i hi0 hi1
    have htrivial (c : N) : S.conjAct (S.inl c) = 1 := by
      ext z
      apply S.inl_injective
      rw [S.inl_conjAct_comm, MulAut.one_apply, ← map_mul, ← map_inv, ← map_mul,
        mul_comm c z, mul_inv_cancel_right]
    simp only [y, dite_eq_left (And.intro hi0 hi1), map_mul, htrivial, hpassive i hi0 hi1, one_mul]
  · intro i hi0 hi1
    exact ⟨b i ⟨hi0, hi1⟩, by
      simpa only [h0, y, dite_eq_left (And.intro hi0 hi1)] using hb i ⟨hi0, hi1⟩⟩

/-- With two active actions whose joint fixed subgroup has at most two
elements, the normalized seven-generator chart uses at most thirty-seven bits. -/
private theorem gWith_normalized_elementary_two_active_seven_lifts_le {N Q : Type}
    [CommGroup N] [CommGroup Q] [Finite N] (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hN : Nat.card N = 8) (hN2 : ∀ a : N, a ^ 2 = 1)
    (α β : MulAut N) (hα : α ≠ 1) (hα2 : α ^ 2 = 1) (hβ : β ≠ 1)
    (hcommon : Nat.card {z : N // α z = z ∧ β z = z} ≤ 2) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 7 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ S.conjAct (x 1) = β ∧
        ∀ i : Fin 7, i ≠ 0 → i ≠ 1 → S.conjAct (x i) = 1) :
    gWith P n ≤ 2 ^ 37 := by
  let FixedA : Set N := {z | α z = z}
  let FixedB : Set N := {z | β z = z}
  let Common : Set N := {z | α z = z ∧ β z = z}
  let A (i : Fin 7) : Set N :=
    if i = 0 then FixedA else if i = 1 then FixedB else Common
  let B (p : ElementarySwapPosition (Fin 7)) : Set N :=
    if p.val.1 = 0 then
      if p.val.2 = 1 then Set.univ else activeSwapRepresentatives α hα2
    else if p.val.1 = 1 then FixedB else Common
  let action (i : Fin 7) : MulAut N := if i = 0 then α else if i = 1 then β else 1
  have hchart := gWith_elementary_extension_chart_le P n action A B (by
    intro E hE hPE
    obtain ⟨S, x, hbij, hactiveA, hactiveB, hpassive⟩ := hP E hE hPE
    obtain ⟨y, hbij', hy0, hy1, hpassive', hsw⟩ :=
      exists_normalized_rank_seven_two_active_lifts S x α hα2 hQ hbij hactiveA hpassive
    have hα' : S.conjAct (y 0) = α := hy0 ▸ hactiveA
    have hβ' : S.conjAct (y 1) = β := hy1 ▸ hactiveB
    have hsq (i : Fin 7) : ∃ a : N, y i ^ 2 = S.inl a := by
      have hk : y i ^ 2 ∈ S.rightHom.ker := by
        change S.rightHom (y i ^ 2) = 1
        rw [map_pow, hQ]
      obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
      exact ⟨a, ha.symm⟩
    choose a ha using hsq
    have hpassiveSq (j i : Fin 7) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
        S.conjAct (y j) (a i) = a i := by
      obtain ⟨b, hb⟩ := chart_swap S (y j) (y i)
      have h := activePairRelation_of_lifts S (y j) (y i) (S.conjAct (y j))
        rfl (hpassive' i hi0 hi1) (a i) b (ha i) hb
      change S.conjAct (y j) (a i) * (a i)⁻¹ * b ^ 2 = 1 at h
      rwa [hN2, mul_one, mul_inv_eq_one] at h
    refine ⟨S, y, hbij', fun i => ?_, fun i => ?_, fun p => ?_⟩
    · by_cases hi : i = 0
      · simpa only [action, hi, ite_eq_left True.intro] using hα'
      · by_cases hi' : i = 1
        · subst i
          simpa [action] using hβ'
        · simpa [action, hi, hi'] using hpassive' i hi hi'
    · by_cases hi : i = 0
      · subst i
        have h := fixed_square_of_active_lift S (y 0) (a 0) (ha 0)
        rw [hα'] at h
        exact ⟨⟨a 0, by simp [A, FixedA, h]⟩, ha 0⟩
      · by_cases hi' : i = 1
        · subst i
          have h := fixed_square_of_active_lift S (y 1) (a 1) (ha 1)
          rw [hβ'] at h
          exact ⟨⟨a 1, by simp [A, FixedB, h]⟩, ha 1⟩
        · have hA := hpassiveSq 0 i hi hi'
          have hB := hpassiveSq 1 i hi hi'
          rw [hα'] at hA
          rw [hβ'] at hB
          exact ⟨⟨a i, by simp [A, Common, hi, hi', hA, hB]⟩, ha i⟩
    · have hj0 : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
      by_cases hi : p.val.1 = 0
      · by_cases hj : p.val.2 = 1
        · obtain ⟨b, hb⟩ := chart_swap S (y p.val.1) (y p.val.2)
          exact ⟨⟨b, by simp [B, hi, hj]⟩, hb⟩
        · obtain ⟨b, hb⟩ := hsw p.val.2 hj0 hj
          exact ⟨⟨b, by simp [B, hi, hj]⟩, by simpa only [hi] using hb⟩
      · have hj1 : p.val.2 ≠ 1 := by
          intro h
          have hlt := p.property
          rw [h] at hlt
          exact hi (by omega)
        obtain ⟨b, hb⟩ := chart_swap S (y p.val.1) (y p.val.2)
        by_cases hi' : p.val.1 = 1
        · have hfa : S.conjAct (y p.val.2) (a p.val.1) = a p.val.1 := by
            rw [hpassive' _ hj0 hj1, MulAut.one_apply]
          have h := activeSwap_fixed_of_fixed_square S _ _ _ _ (ha p.val.1) hfa hb (hN2 b)
          rw [hi', hβ'] at h
          exact ⟨⟨b, by simp [B, hi', FixedB, h]⟩, hb⟩
        · have hA := fixed_swap_of_passive_lifts S (y 0) (y p.val.1) (y p.val.2)
            (hpassive' _ hi hi') (hpassive' _ hj0 hj1) b hb
          have hB := fixed_swap_of_passive_lifts S (y 1) (y p.val.1) (y p.val.2)
            (hpassive' _ hi hi') (hpassive' _ hj0 hj1) b hb
          rw [hα'] at hA
          rw [hβ'] at hB
          exact ⟨⟨b, by simp [B, hi, hi', Common, hA, hB]⟩, hb⟩)
  let aBudget (i : Fin 7) : ℕ := if i = 0 then 4 else if i = 1 then 4 else 2
  let bBudget (p : ElementarySwapPosition (Fin 7)) : ℕ :=
    if p.val.1 = 0 then if p.val.2 = 1 then 8 else 2 else if p.val.1 = 1 then 4 else 2
  have hFA : Nat.card FixedA ≤ 4 := card_fixed_automorphism_order_eight_le hN α hα
  have hFB : Nat.card FixedB ≤ 4 := card_fixed_automorphism_order_eight_le hN β hβ
  have hC : Nat.card Common ≤ 2 := hcommon
  have hR := card_activeSwapRepresentatives_le hN hN2 α hα hα2
  have hA (i : Fin 7) : Nat.card (A i) ≤ aBudget i := by
    by_cases hi : i = 0
    · simpa only [A, aBudget, ite_eq_left hi] using hFA
    · by_cases hi' : i = 1
      · simpa only [A, aBudget, ite_eq_right hi, ite_eq_left hi'] using hFB
      · simpa only [A, aBudget, ite_eq_right hi, ite_eq_right hi'] using hC
  have hB (p : ElementarySwapPosition (Fin 7)) : Nat.card (B p) ≤ bBudget p := by
    by_cases hi : p.val.1 = 0
    · by_cases hj : p.val.2 = 1
      · simp [B, bBudget, hi, hj, hN]
      · simpa only [B, bBudget, ite_eq_left hi, ite_eq_right hj] using hR
    · by_cases hi' : p.val.1 = 1
      · simpa only [B, bBudget, ite_eq_right hi, ite_eq_left hi'] using hFB
      · simpa only [B, bBudget, ite_eq_right hi, ite_eq_right hi'] using hC
  exact hchart.trans ((Nat.mul_le_mul
    (prod_le_prod fun i _ => hA i) (prod_le_prod fun p _ => hB p)).trans (by decide +kernel))


private def secondCoordinate : (Fin 7 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj 1

private def markSecondByFirst : RankSevenBinaryQuotient ≃* RankSevenBinaryQuotient :=
  (LinearEquiv.transvection (f := secondCoordinate) (v := Pi.single 0 1)
    (by
      change (Pi.single (0 : Fin 7) 1 : Fin 7 → ZMod 2) 1 = 0
      rw [Pi.single_eq_of_ne (by decide : (1 : Fin 7) ≠ 0)])).toAddEquiv.toMultiplicative

private theorem markSecondByFirst_apply (i : Fin 7) :
    markSecondByFirst (rankSevenVector i) =
      if i = 1 then rankSevenVector i * rankSevenVector 0 else rankSevenVector i := by
  apply Multiplicative.toAdd.injective
  change Pi.single i 1 + secondCoordinate (Pi.single i 1) • Pi.single 0 1 = _
  by_cases hi : i = 1
  · subst i
    rw [ite_eq_left rfl]
    change Pi.single (1 : Fin 7) 1 + (Pi.single (1 : Fin 7) 1 : Fin 7 → ZMod 2) 1 • Pi.single 0 1 =
      Pi.single 1 1 + Pi.single 0 1
    rw [Pi.single_eq_same, one_smul]
  · rw [ite_eq_right hi]
    change Pi.single i 1 + (Pi.single i 1 : Fin 7 → ZMod 2) 1 • Pi.single 0 1 = Pi.single i 1
    rw [Pi.single_eq_of_ne (Ne.symm hi), zero_smul, add_zero]

set_option maxHeartbeats 800000 in
private theorem exists_normalized_rank_seven_four_chart (ρ : MulAut ElementaryKernelEight)
    (σ : Fin 2 → MulAut ElementaryKernelEight) (hρ : ρ ≠ 1) (hρ2 : ρ ^ 2 = 1)
    (hplane : ∀ z, ρ z = z ↔ σ 1 z = z)
    (hrep : ∀ α β : MulAut ElementaryKernelEight,
      α ^ 2 = 1 → β ^ 2 = 1 → α ≠ 1 → β ≠ 1 → β ≠ α → Commute α β →
      ∃ (e : MulAut ElementaryKernelEight) (i : Fin 2),
        MulAut.conj e α = ρ ∧ (MulAut.conj e β = σ i ∨ MulAut.conj e β = ρ * σ i))
    (P : FiniteGrp.{0}) (hP : Nat.card P = 1024) (hr : Group.rank P = 7)
    (u : frattini P ≃* ElementaryKernelEight) (hi : (centralizer (frattini P : Set P)).index = 4) :
    ∃ (T : GroupExtension ElementaryKernelEight P RankSevenBinaryQuotient) (x : Fin 7 → P),
      Function.Bijective (elementaryExtensionWord T x) ∧
        T.conjAct (x 0) = ρ ∧ T.conjAct (x 1) = σ 0 ∧
        ∀ i : Fin 7, i ≠ 0 → i ≠ 1 → T.conjAct (x i) = 1 := by
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨S, hker⟩ := rank_seven_elementary_frattini_extension P hp hr u
  let φ := S.quotientActionOfCommKernel
  have hφ : Nat.card φ.range = 4 := by
    change Nat.card S.quotientActionOfCommKernel.range = 4
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hker]
    exact hi
  obtain ⟨w, α, β, hα, hβ, hne, hα2, hβ2, hfirst, hsecond, hrest⟩ :=
    exists_two_active_binary_action 5 φ hφ
  change φ (w (rankSevenVector 0)) = α at hfirst
  change φ (w (rankSevenVector 1)) = β at hsecond
  change ∀ i : Fin 7, 2 ≤ i.val → φ (w (rankSevenVector i)) = 1 at hrest
  have hcomm : Commute α β := by
    show α * β = β * α
    rw [← hfirst, ← hsecond]
    rw [← map_mul φ, ← map_mul φ, mul_comm (w (rankSevenVector 0)) (w (rankSevenVector 1))]
  obtain ⟨a, j, haj, hb⟩ := hrep α β hα2 hβ2 hα hβ hne.symm hcomm
  let ψ := (MulAut.conj a).toMonoidHom.comp (φ.comp w.toMonoidHom)
  have h0 : ψ (rankSevenVector 0) = ρ := by
    change MulAut.conj a (φ (w (rankSevenVector 0))) = ρ
    rw [hfirst]
    exact haj
  have h1 : ψ (rankSevenVector 1) = σ j ∨ ψ (rankSevenVector 1) = ρ * σ j := by
    change MulAut.conj a (φ (w (rankSevenVector 1))) = σ j ∨
      MulAut.conj a (φ (w (rankSevenVector 1))) = ρ * σ j
    rw [hsecond]
    exact hb
  have hp' (i : Fin 7) (hi0 : i ≠ 0) (hi1 : i ≠ 1) : ψ (rankSevenVector i) = 1 := by
    have hi' : 2 ≤ i.val := by omega
    change MulAut.conj a (φ (w (rankSevenVector i))) = 1
    rw [hrest i hi', map_one]
  have hmarked : ∃ w' : RankSevenBinaryQuotient ≃* RankSevenBinaryQuotient,
      ψ (w' (rankSevenVector 0)) = ρ ∧ ψ (w' (rankSevenVector 1)) = σ j ∧
      ∀ i : Fin 7, i ≠ 0 → i ≠ 1 → ψ (w' (rankSevenVector i)) = 1 := by
    rcases h1 with hj | hj
    · exact ⟨MulEquiv.refl _, h0, hj, hp'⟩
    · refine ⟨markSecondByFirst, ?_, ?_, fun i hi0 hi1 => ?_⟩
      · rw [markSecondByFirst_apply, ite_eq_right (by decide : (0 : Fin 7) ≠ 1), h0]
      · rw [markSecondByFirst_apply, ite_eq_left rfl, mul_comm (rankSevenVector 1) (rankSevenVector 0),
          map_mul, h0, hj, ← mul_assoc, ← pow_two, hρ2, one_mul]
      · rw [markSecondByFirst_apply, ite_eq_right hi1]
        exact hp' i hi0 hi1
  obtain ⟨w', hw0, hw1, hwp⟩ := hmarked
  let V := changeKernel a.symm S
  let U := w'.trans w
  let T := remarkExtensionQuotient V U.symm
  choose x hx using fun i : Fin 7 => S.rightHom_surjective (U (rankSevenVector i))
  have hT (i : Fin 7) : T.rightHom (x i) = rankSevenVector i := by
    change U.symm (S.rightHom (x i)) = _
    rw [hx i, U.symm_apply_apply]
  have hact (p : P) : V.conjAct p = MulAut.conj a (S.conjAct p) := by
    apply MulEquiv.ext
    intro z
    apply V.inl_injective
    rw [V.inl_conjAct_comm]
    change p * S.inl (a.symm z) * p⁻¹ = S.inl (a.symm ((MulAut.conj a) (S.conjAct p) z))
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, a.symm_apply_apply]
    exact (S.inl_conjAct_comm (e := p) (n := a.symm z)).symm
  have hTx (i : Fin 7) : T.conjAct (x i) = ψ (w' (rankSevenVector i)) := by
    rw [remarkExtensionQuotient_conjAct, hact, S.conjAct_eq_quotientActionOfCommKernel_comp]
    change MulAut.conj a (φ (S.rightHom (x i))) =
      MulAut.conj a (φ (U (rankSevenVector i)))
    exact congrArg (fun q => MulAut.conj a (φ q)) (hx i)
  have hchart := elementaryExtensionWord_bijective_of_binary_lifts T x hT
  have hx₀ := (hTx 0).trans hw0
  have hx₁ := (hTx 1).trans hw1
  have hxP : ∀ i : Fin 7, i ≠ 0 → i ≠ 1 → T.conjAct (x i) = 1 :=
    fun i hi0 hi1 => (hTx i).trans (hwp i hi0 hi1)
  have hj : j ≠ 1 := by
    intro hj
    have hx₁' : T.conjAct (x 1) = σ 1 := by simpa only [hj] using hx₁
    let W : Subgroup ElementaryKernelEight := ρ.toMonoidHom.eqLocus (MonoidHom.id _)
    have hfix : ∀ i, T.conjAct (x i) = 1 ∨
        ∀ z : ElementaryKernelEight, z ∈ W ↔ T.conjAct (x i) z = z := by
      intro i
      by_cases hi0 : i = 0
      · subst i
        right
        intro z
        rw [hx₀]
        exact Iff.rfl
      · by_cases hi1 : i = 1
        · subst i
          right
          intro z
          rw [hx₁']
          exact hplane z
        · exact Or.inl (hxP i hi0 hi1)
    have hFr : T.inl.range = frattini P := by
      change ((S.inl).comp a.symm.toMonoidHom).range = _
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr a.symm.surjective,
        Subgroup.map_top, S.range_inl_eq_ker_rightHom, hker]
    have htop := common_fixed_subgroup_eq_top_of_frattini_chart T x W hp hFr
      elementaryKernelEight_square rankSevenBinaryQuotient_square hchart hfix
      ⟨0, fun h => hρ (hx₀.symm.trans h)⟩
    apply hρ
    apply MulEquiv.ext
    intro z
    have hz : z ∈ W := htop ▸ mem_top z
    exact hz
  have hj0 : j = 0 := by
    have hjv : j.val ≠ 1 := fun h => hj (Fin.ext h)
    apply Fin.ext
    omega
  exact ⟨T, x, hchart, hx₀, by simpa only [hj0] using hx₁, hxP⟩

/-- The noncentral elementary Frattini family at rank seven has at most
`2 ^ 37` classes at order 1024. -/
theorem order1024_rank_seven_elementary_noncentral_frattini_classes_le :
    gWith (fun P => Group.rank P = 7 ∧ Nonempty (frattini P ≃* ElementaryKernelEight) ∧
      ¬ frattini P ≤ center P) 1024 ≤ 2 ^ 37 := by
  obtain ⟨ρ, σ, hρ, hρ2, hσ, hcommon, hplane, hrep⟩ :=
    exists_elementary_eight_two_active_representatives
  refine gWith_normalized_elementary_two_active_seven_lifts_le _ _
    elementaryKernelEight_card elementaryKernelEight_square ρ (σ 0) hρ hρ2 (hσ 0)
    (hcommon 0) rankSevenBinaryQuotient_square ?_
  rintro P hP ⟨hr, ⟨u⟩, hn⟩
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  have hcases := (elementary_frattini_eight_centralizer_index_cases hp u).1
  have h4 : (centralizer (frattini P : Set P)).index = 4 := by
    rcases hcases with h1 | h2 | h4
    · exfalso
      apply hn
      have htop := Subgroup.index_eq_one.mp h1
      intro z hz
      apply Subgroup.mem_center_iff.mpr
      intro x
      have hx : x ∈ centralizer (frattini P : Set P) := htop.symm ▸ Subgroup.mem_top x
      exact (Subgroup.mem_centralizer_iff.mp hx z hz).symm
    · exact (rank_seven_elementary_centralizer_index_ne_two P hp hr u h2).elim
    · exact h4
  exact exists_normalized_rank_seven_four_chart ρ σ hρ hρ2 hplane hrep P hP hr u h4

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_seven_elementary_noncentral_frattini_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_seven_elementary_noncentral_frattini_classes_le

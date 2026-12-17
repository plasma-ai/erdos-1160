module

public import Erdos1160.HigmanNoncentralElementaryFourHighAlternatingCount
public import Erdos1160.HigmanNoncentralThirdLayerFourExhaustion

import Erdos1160.BinarySurjectionCoordinates
import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
import Erdos1160.HigmanNoncentralThirdLayerFourAttachment
import Erdos1160.HigmanNoncentralThirdLayerFourBasis
import Erdos1160.NoncentralElementaryThirdLayerFourPairing
import Erdos1160.NoncentralElementaryThirdLayerFourRank
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped BigOperators commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- High-rank groups whose noncentral third layer of order four is elementary. -/
def HasNoncentralElementaryThirdLayerOrderFourHighRank (G : FiniteGrp.{0}) : Prop :=
  HasNoncentralThirdLayerOrderFourHighRank G ∧ ∀ z ∈ ThirdLayer G, z ^ 2 = 1

private theorem pow_binary_injective {G : Type*} [Group G] {z : G} (hz : z ≠ 1) :
    Function.Injective (fun b : ZMod 2 => z ^ b.val) := by
  intro b c h
  rcases zmod_two_cases b with rfl | rfl <;> rcases zmod_two_cases c with rfl | rfl
  · rfl
  · exact (hz (by simpa [ZMod.val_one_eq_one_mod] using h.symm)).elim
  · exact (hz (by simpa [ZMod.val_one_eq_one_mod] using h)).elim
  · rfl

private theorem decode_fourthLayer_bit {G : Type*} [Group G] (e : FourthLayer G ≃* Multiplicative (ZMod 2))
    (z : FourthLayer G) (hz : (z : G) ≠ 1) (b : ZMod 2) :
    ((e.symm (Multiplicative.ofAdd b) : FourthLayer G) : G) = (z : G) ^ b.val := by
  rcases zmod_two_cases b with rfl | rfl
  · simp
  · have h : (e z).toAdd = 1 := by
      rcases zmod_two_cases (e z).toAdd with h | h
      · have ho : e z = 1 := Multiplicative.toAdd.injective h
        exact (hz (congrArg Subtype.val (e.injective (ho.trans e.map_one.symm)))).elim
      · exact h
    have he : e z = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h
    simp [← he, ZMod.val_one_eq_one_mod]

private theorem commutator_char_iff {G : Type*} [Group G] (a : G →* Multiplicative (ZMod 2))
    (α : FirstSpace G →ₗ[ZMod 2] ZMod 2)
    (hα : ∀ g : G, α (firstClass g) = (a g).toAdd)
    (ha : ∀ g : G, a g = 1 ↔ ∀ u : ThirdLayer G, Commute (u : G) g) (g : G) :
    α (firstClass g) = 0 ↔ ∀ z ∈ ThirdLayer G, Commute g z := by
  rw [hα]
  constructor
  · intro h z hz
    exact ((ha g).mp (Multiplicative.toAdd.injective h) ⟨z, hz⟩).symm
  · intro h
    have he := (ha g).mpr fun z => (h z z.property).symm
    rw [he]
    rfl

private theorem lower_alternating_finrank_le {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Module.Finite (ZMod 2) W] {k s : ℕ} (hs : 2 * s ≤ k)
    (B : LinearMap.BilinForm (ZMod 2) W) (b : Module.Basis (Fin k) (ZMod 2) W)
    (hB : ∀ i j : Fin k, B (b i) (b j) = binaryAlternatingEntry s i.val j.val) :
    Module.finrank (ZMod 2) B.range ≤ 2 * s := by
  let v (i : Fin (2 * s)) := B.rangeRestrict (b (i.castLE hs))
  have hspan : Submodule.span (ZMod 2) (Set.range v) = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp t.property
    have htx : t = B.rangeRestrict x := Subtype.ext hx.symm
    rw [htx, ← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases hi : i.val < 2 * s
    · exact Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩
    · have hz : B (b i) = 0 := by
        apply b.ext
        intro j
        rw [hB, LinearMap.zero_apply, binaryAlternatingEntry]
        apply ite_eq_right
        omega
      exact (show B.rangeRestrict (b i) = 0 from Subtype.ext hz) ▸ Submodule.zero_mem _
  simpa only [Fintype.card_fin] using finrank_le_of_span_eq_top hspan

set_option maxHeartbeats 1200000 in
/-- Every elementary noncentral order-four group of high rank has a chart
with at least four alternating coordinates. -/
theorem noncentralElementaryThirdLayerOrderFourHighRank_chart_cover (G : FiniteGrp.{0}) {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasNoncentralElementaryThirdLayerOrderFourHighRank G) :
    ∃ d k s : ℕ, (d + 1) + (4 + k) + 2 = n ∧ 2 ≤ s ∧ 2 * s ≤ 4 + k ∧
      HasHighAlternatingNoncentralFourChart (d := d) (k := k) s G := by
  obtain ⟨⟨hK, hnc, p, c, ⟨hp, hc, _⟩, hRank⟩, h₂⟩ := h
  let R := SecondLayer G
  let K := ThirdLayer G
  let L := FourthLayer G
  let V := FirstSpace G
  let W := SecondSpace G
  let hpG : IsPGroup 2 G := IsPGroup.of_card hG
  let d' := Group.rank G
  let k' := n - d' - 2
  have hd'₂ : d' + 2 ≤ n := rank_add_two_le_of_thirdLayer hG hK
  have hd'k' : d' + k' + 2 = n := by dsimp [k']; omega
  have horder : (2 + k') + d' = n := by omega
  obtain ⟨hd', hk'⟩ := thirdLayer_dimensions_of_order (hG.trans (congrArg (2 ^ ·) horder.symm))
    (rfl : Group.rank G = d') hK
  let _ : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let _ : Finite W := finite_exponentTwoLayerSpace R
  let _ : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let _ : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨e, B, hmem, hBAlt, _, hB⟩ :=
    exists_nonzero_secondLayer_alternatingForm_of_noncentral_elementary_four hpG hK hnc h₂
  have hzero (u : R) (x : G) :
      c (secondClass u) (firstClass x) = 0 ↔ (mixedCommutator x u : G) ∈ L := by
    rw [hc, ← hp]
    constructor
    · intro h
      exact Multiplicative.toAdd.injective (show (p (mixedCommutator x u)).toAdd =
        (1 : Multiplicative (ZMod 2)).toAdd from h)
    · exact congrArg Multiplicative.toAdd
  have hB3 := hRank.trans_eq (rank_mixed_pairing_eq_rank_secondLayer_form_of_noncentral_elementary_four
    hpG hK hnc h₂ e B hmem hB c hzero)
  obtain ⟨s, hs, bW, hbW⟩ := exists_binaryAlternatingBasis k' hk' B hBAlt
  have hs₂ : 2 ≤ s := by
    have hh := hB3.trans (lower_alternating_finrank_le hs B bW hbW)
    omega
  have hk'₄ : 4 ≤ k' := by omega
  let d := d' - 1
  let k := k' - 4
  have hk₂ : 4 + k = k' := by dsimp [k]; omega
  let wB := bW.reindex (finCongr hk₂.symm)
  let w := wB.equivFun
  obtain ⟨z, a, hz, hp0, hp1, hcent, hz_ne, hz0, hz1, hzL, ha, _, hact, haCent⟩ :=
    exists_noncentralFour_bottom_basis hpG hK hnc p hp
  obtain ⟨α, hα₀⟩ := exists_binary_character_linear_form a
  have hα (g : G) : α (firstClass g) = (a g).toAdd := hα₀ g
  have hChar := commutator_char_iff a α hα haCent
  have hL : Nat.card L = 2 := exponentTwoLayer_card_two_of_noncentral_card_four hpG K hK hnc
  have hLR : L ≤ R := (exponentTwoLayer_le K).trans (exponentTwoLayer_le R)
  have hCK (r : R) (z' : G) (hz' : z' ∈ K) : Commute (r : G) z' :=
    secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL r ⟨z', hz'⟩
  have habel (x : G) (hx : x ∈ K) (y : G) (hy : y ∈ K) : Commute x y :=
    hCK ⟨x, exponentTwoLayer_le R hx⟩ y hy
  let eL : L ≃* Multiplicative (ZMod 2) := (Subgroup.subgroupOfEquivOfLe hLR).symm.trans e
  let zL : L := ⟨z 0, (hp _).mp hp0⟩
  have hbit (b : ZMod 2) : ((eL.symm (Multiplicative.ofAdd b) : L) : G) = (z 0 : G) ^ b.val :=
    decode_fourthLayer_bit eL zL hz_ne b
  let A : V →ₗ[ZMod 2] (Fin 1 → ZMod 2) := LinearMap.pi (fun _ => α)
  have hA : Function.Surjective A := by
    intro f
    obtain ⟨g, hg⟩ := ha (Multiplicative.ofAdd (f 0))
    refine ⟨firstClass g, ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    change α (firstClass g) = f i
    rw [hα, hg, hi, toAdd_ofAdd]
  obtain ⟨hd₁, v₀, hv₀⟩ := exists_binary_coordinate_equiv_of_surjective hd' A hA
  have hd₁' : d' = d + 1 := by dsimp [d]; omega
  let v : V ≃ₗ[ZMod 2] (Fin (d + 1) → ZMod 2) :=
    v₀.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hd₁').symm)
  obtain ⟨x, y, hx, hy⟩ := exists_noncentralFour_basis_lifts v w
  have hwUnit (j : Fin (4 + k)) : w (wB j) = Pi.single j 1 := by
    funext l
    change wB.equivFun (wB j) l = (Pi.single j 1 : Fin (4 + k) → ZMod 2) l
    simp only [Module.Basis.equivFun_self, Pi.single_apply, eq_comm (a := j) (b := l)]
  have hwB (j : Fin (4 + k)) : secondClass (y j) = wB j := w.injective ((hy j).trans (hwUnit j).symm)
  have hαx (i : Fin (d + 1)) : α (firstClass (x i)) = if i = 0 then 1 else 0 := by
    have h := hv₀ (firstClass (x i)) 0
    change α (firstClass (x i)) = v₀ (firstClass (x i)) ⟨0, hd₁⟩ at h
    have hv : v (firstClass (x i)) 0 = v₀ (firstClass (x i)) ⟨0, hd₁⟩ := rfl
    rw [← hv, hx, Pi.single_apply] at h
    simpa only [eq_comm (a := i) (b := 0)] using h
  have haₓ (i : Fin (d + 1)) (hi : i ≠ 0) : ∀ z' ∈ K, Commute (x i) z' :=
    (hChar (x i)).mp (by simp [hαx, hi])
  have hBxy (i j : Fin (4 + k)) :
      B (secondClass (y i)) (secondClass (y j)) = binaryAlternatingEntry s i.val j.val := by
    rw [hwB, hwB]
    simpa only [wB, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, Fin.val_cast] using
      hbW ((finCongr hk₂.symm).symm i) ((finCongr hk₂.symm).symm j)
  have hBcoord (t : W) (j : Fin (4 + k)) : B t (secondClass (y j)) =
      ∑ l, w t l * binaryAlternatingEntry s l.val j.val := by
    have hr : (∑ l, w t l • wB l) = t := by
      simpa only [w, Module.Basis.equivFun_apply] using wB.sum_repr t
    calc
      _ = B (∑ l, w t l • wB l) (secondClass (y j)) := by rw [hr]
      _ = _ := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          ← hwB, hBxy]
  have hWzero (t : W) (ht : t ∈ B.ker) (l : Fin 4) : w t (l.castAdd k) = 0 := by
    let jv := if l.val % 2 = 0 then l.val + 1 else l.val - 1
    have hj : jv < 4 := by dsimp [jv]; split <;> omega
    let j : Fin (4 + k) := ⟨jv, by omega⟩
    have heq (a : ℕ) : (a / 2 = jv / 2 ∧ a ≠ jv ∧ a / 2 < s) ↔ a = l.val := by
      by_cases hl : l.val % 2 = 0
      · simp only [jv, ite_eq_left hl]
        omega
      · simp only [jv, ite_eq_right hl]
        omega
    have he (i : Fin (4 + k)) : binaryAlternatingEntry s i.val j.val =
        if i = l.castAdd k then 1 else 0 := by
      simp only [binaryAlternatingEntry, show j.val = jv from rfl, heq, Fin.ext_iff, Fin.val_castAdd]
    have hb := hBcoord t j
    rw [LinearMap.mem_ker.mp ht, LinearMap.zero_apply] at hb
    simpa [he] using hb.symm
  have hXX (g : G) : ⁅g, (z 1 : G)⁆ ∈ L := by
    rw [← commutatorElement_inv (z 1 : G) g]
    exact L.inv_mem (mem_sup_left (commutator_mem_commutator (z 1).property (mem_top g)))
  have hYY (u v : R) : ⁅(u : G), (v : G)⁆ ∈ L := hmem u v
  obtain ⟨C, T, hTx, hTy, hTz, hCoeff, hSquare, _⟩ := exists_noncentralFourChart_of_lifts v w x y hx hy
    z hz p hp0 hp1 hcent hz0 hzL hz1 (fun j => hCK (y j) _ (z 1).property) hYY hXX
  let u : Fin (d + 1) → R := Fin.cases ⟨(x 0) ^ 2, square_mem_exponentTwoLayer (mem_top _)⟩
    (fun i => secondCommutator (x 0) (x i.succ))
  have hU (i : Fin (d + 1)) : (C.coeff ⟨(0, i), Fin.zero_le i⟩).1 = w (secondClass (u i)) := by
    refine Fin.cases (hSquare 0) (fun i => ?_) i
    exact hCoeff ⟨(0, i.succ), Fin.zero_le _⟩ (Fin.succ_pos i)
  have hCross (i : Fin (d + 1)) (j : Fin (4 + k)) :
      ⁅(u i : G), (y j : G)⁆ = ⁅x 0, ⁅x i, (y j : G)⁆⁆ := by
    refine Fin.cases ?_ (fun i => ?_) i
    · apply mixed_square_commutator_eq_nested_of_sq_eq_one
      exact h₂ _ (mixedCommutator (x 0) (y j)).property
    · exact nested_commutator_eq_of_centralizes_values habel (x 0) (x i.succ) (y j : G)
        (fun g => (mixedCommutator g (y j)).property) (haₓ _ (Fin.succ_ne_zero i))
  have hx0z1 : ⁅x 0, (z 1 : G)⁆ = z 0 := by
    have h0 : (a (x 0)).toAdd = 1 := (hα _).symm.trans (by simp [hαx])
    have hzInv : (z 0 : G)⁻¹ = z 0 := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hz0)
    rw [← commutatorElement_inv (z 1 : G) (x 0), hact, h0]
    simpa [ZMod.val_one_eq_one_mod] using hzInv
  have hNested (i : Fin (d + 1)) (j : Fin (4 + k)) :
      ⁅x 0, ⁅x i, (y j : G)⁆⁆ = (z 0 : G) ^ (C.action i j 1).val := by
    have he := T.action_eq i j
    rw [hTx, hTy, hTz] at he
    rw [he]
    change ⁅x 0, (1 * (z 1 : G) ^ (C.action i j 1).val) * (z 0 : G) ^ (C.action i j 0).val⁆ = _
    have hc : Commute (x 0) (z 0 : G) := mem_center_iff.mp hcent (x 0)
    rw [one_mul, commutatorElement_mul_right_eq_mul_conj, (hc.pow_right _).commutator_eq, mul_one,
      mul_inv_cancel_right]
    rcases zmod_two_cases (C.action i j 1) with h | h
    · simp [h]
    · simp [h, ZMod.val_one_eq_one_mod, hx0z1]
  have hProjected (i : Fin (d + 1)) (j : Fin (4 + k)) : C.action i j 1 =
      ∑ l, (C.coeff ⟨(0, i), Fin.zero_le i⟩).1 l * binaryAlternatingEntry s l.val j.val := by
    have hbit' : ⁅(u i : G), (y j : G)⁆ = (z 0 : G) ^ (B (secondClass (u i)) (secondClass (y j))).val := by
      let l : L := ⟨⁅(u i : G), (y j : G)⁆, hYY (u i) (y j)⟩
      have hl : (eL l).toAdd = B (secondClass (u i)) (secondClass (y j)) := (hB _ _).symm
      have hf := hbit (eL l).toAdd
      rw [ofAdd_toAdd, eL.symm_apply_apply, hl] at hf
      exact hf
    have he := pow_binary_injective hz_ne ((hNested i j).symm.trans ((hCross i j).symm.trans hbit'))
    exact he.trans (by simpa only [hU i] using hBcoord (secondClass (u i)) j)
  refine ⟨d, k, s, by omega, hs₂, by omega, C, ?_, ⟨T⟩⟩
  refine ⟨?_, ?_, ?_, ?_, hProjected⟩
  · apply pow_binary_injective hz_ne
    have he := T.z1_square
    rw [hTz] at he
    rw [h₂ _ (z 1).property] at he
    simpa using he.symm
  · intro i
    apply pow_binary_injective hz_ne
    have he := T.base_action_eq i
    rw [hTx, hTz] at he
    have hi : ⁅x i, (z 1 : G)⁆ = ((z 0 : G) ^ (a (x i)).toAdd.val)⁻¹ :=
      (commutatorElement_inv (z 1 : G) (x i)).symm.trans (congrArg Inv.inv (hact (x i)))
    have hzInv : (z 0 : G)⁻¹ = z 0 := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hz0)
    rw [← inv_pow, hzInv, ← hα, hαx] at hi
    exact he.symm.trans hi
  · intro u
    apply pow_binary_injective hz_ne
    have hT' := T.lower_comm u
    rw [hTy, hTz] at hT'
    let i := u.val.val.1
    let j := u.val.val.2
    have h' : ⁅(y i : G), (y j : G)⁆ = (z 0 : G) ^ (B (secondClass (y i)) (secondClass (y j))).val := by
      let l : L := ⟨⁅(y i : G), (y j : G)⁆, hYY (y i) (y j)⟩
      have hl : (eL l).toAdd = B (secondClass (y i)) (secondClass (y j)) := (hB _ _).symm
      have hf := hbit (eL l).toAdd
      rw [ofAdd_toAdd, eL.symm_apply_apply, hl] at hf
      exact hf
    rw [hBxy] at h'
    exact hT'.symm.trans h'
  · intro q hq l
    have hi : q.val.1 ≠ 0 := by intro he; simp [he] at hq
    have hj : q.val.2 ≠ 0 := by
      have hl : q.val.1.val ≤ q.val.2.val := q.property
      intro he
      simp [he] at hl
      omega
    let H := a.ker
    have hH (g : H) (z' : G) (hz' : z' ∈ K) : Commute (g : G) z' :=
      ((haCent g).mp g.property ⟨z', hz'⟩).symm
    have hxH (i : Fin (d + 1)) (hi : i ≠ 0) : x i ∈ H :=
      (haCent (x i)).mpr fun z' => (haₓ i hi z' z'.property).symm
    by_cases hq' : q.val.1 < q.val.2
    · rw [hCoeff q hq']
      let u := secondCommutator (x q.val.1) (x q.val.2)
      have hker := (secondLayer_quotient_mem_ker_form_iff_commute e B hmem hB u).mpr fun t =>
        (lower_commute_commutator_of_centralizes_nextLayer t ⟨x q.val.1, hxH _ hi⟩ ⟨x q.val.2, hxH _ hj⟩ hH habel).symm
      exact hWzero _ hker l
    · have he : q.val.1 = q.val.2 := q.property.antisymm (le_of_not_gt hq')
      have hqeq : q = ⟨(q.val.1, q.val.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl he.symm)
      rw [hqeq, hSquare]
      let u : R := ⟨(x q.val.1) ^ 2, square_mem_exponentTwoLayer (mem_top _)⟩
      have hker := (secondLayer_quotient_mem_ker_form_iff_commute e B hmem hB u).mpr fun t =>
        (lower_commute_square_of_centralizes_nextLayer t (x q.val.1) (hCK t) (haₓ _ hi)).symm
      exact hWzero _ hker l

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.noncentralElementaryThirdLayerOrderFourHighRank_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.noncentralElementaryThirdLayerOrderFourHighRank_chart_cover

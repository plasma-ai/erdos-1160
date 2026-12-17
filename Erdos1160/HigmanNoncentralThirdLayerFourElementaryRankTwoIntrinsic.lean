module

public import Erdos1160.HigmanNoncentralThirdLayerFourElementaryRankTwoProfile
public import Erdos1160.HigmanNoncentralThirdLayerFourElementaryRankTwoCount

import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
import Erdos1160.HigmanNoncentralElementaryFourBases
import Erdos1160.HigmanNoncentralThirdLayerFourAttachment
import Erdos1160.HigmanNoncentralThirdLayerFourBasis
import Erdos1160.NoncentralElementaryThirdLayerFourPairing

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped BigOperators commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

private theorem two_le_rank_of_noncentral_thirdLayer {G : FiniteGrp.{0}}
    (h : ¬ ThirdLayer G ≤ center G) : 2 ≤ Group.rank G := by
  by_contra! hr
  obtain ⟨S, hS, hgen⟩ := Group.rank_spec G
  obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (hS.trans_le (by omega))
  have hz : zpowers a = ⊤ := by
    apply top_unique
    rw [← hgen, closure_le]
    intro y hy
    rw [Finset.mem_singleton.mp (ha hy)]
    exact mem_zpowers a
  let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, hz⟩
  let : CommGroup G := IsCyclic.commGroup
  exact h fun x _ => mem_center_iff.mpr fun g => mul_comm g x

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

private theorem strict_binaryAlternatingEntry_one {k : ℕ} {i j : Fin k} (h : i < j) :
    binaryAlternatingEntry 1 i.val j.val = if i.val = 0 ∧ j.val = 1 then 1 else 0 := by
  unfold binaryAlternatingEntry
  have h' : i.val < j.val := h
  have he : (i.val / 2 = j.val / 2 ∧ i.val ≠ j.val ∧ i.val / 2 < 1) ↔ (i.val = 0 ∧ j.val = 1) := by
    omega
  simp only [he]

private theorem one_bitWord_of_zero_second {G : Type*} [Group G] (z : Fin 2 → G) {b : Fin 2 → ZMod 2}
    (hb : b 1 = 0) : bitWord z b = z 0 ^ (b 0).val := by
  change (1 * z 1 ^ (b 1).val) * z 0 ^ (b 0).val = _
  simp [hb]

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

set_option maxHeartbeats 1000000 in
/-- Every noncentral elementary order-four group with a rank-two lower form
admits a counted chart. -/
theorem noncentralElementaryThirdLayerOrderFourRankTwo_projected_chart_cover (G : FiniteGrp.{0}) {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasNoncentralElementaryThirdLayerOrderFourRankTwo G) :
    ∃ d k : ℕ, (d + 1) + (k + 2) + 2 = n ∧ 1 ≤ d ∧
      ∃ r : ℕ, r ≤ d ∧ ∃ hr : r ≤ k, HasProjectedElementaryRankTwoNoncentralFourChart (d := d) hr G := by
  obtain ⟨hK, hnc, h₂, e, B, hmem, hBAlt, hB, hBrank⟩ := h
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
  have hd'₀ : 2 ≤ d' := two_le_rank_of_noncentral_thirdLayer hnc
  have hk'₀ : 2 ≤ k' := hBrank.symm.le.trans ((LinearMap.finrank_range_le B).trans_eq hk')
  let d := d' - 1
  let k := k' - 2
  have hd₁ : 1 + d = d' := by dsimp [d]; omega
  have hk₂ : 2 + k = k' := by dsimp [k]; omega
  obtain ⟨p, _, _, hp, _, _, _, _, _⟩ := exists_noncentralFour_projected_relations hpG hK hnc
  obtain ⟨z, a, hz, hp0, hp1, hcent, hz_ne, hz0, hz1, hzL, ha, _, hact, haCent⟩ :=
    exists_noncentralFour_bottom_basis hpG hK hnc p hp
  obtain ⟨α, hα₀⟩ := exists_binary_character_linear_form a
  have hα (g : G) : α (firstClass g) = (a g).toAdd := hα₀ g
  have hαne : α ≠ 0 := by
    intro he
    obtain ⟨g, hg⟩ := ha (Multiplicative.ofAdd (1 : ZMod 2))
    have h := hα g
    rw [he, LinearMap.zero_apply, hg, toAdd_ofAdd] at h
    exact zero_ne_one h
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
  obtain ⟨b, hb⟩ := exists_radical_pairing_of_noncentral_elementary_four hpG hK hnc h₂ e B hmem hB α hChar eL
  obtain ⟨r, hrd, hrk, _, vB₀, wB₀, hB₀, sB₀, haB, hωB, hv0, hw0, hbB⟩ :=
    exists_noncentralElementaryFour_bases α hαne B hBAlt hBrank b (hd'.trans hd₁.symm) (hk'.trans hk₂.symm)
  let vB := vB₀.reindex (finCongr (Nat.add_comm 1 d))
  let wB := wB₀.reindex (finCongr (Nat.add_comm 2 k))
  let v := vB.equivFun
  let w := wB.equivFun
  obtain ⟨x, y, hx, hy⟩ := exists_noncentralFour_basis_lifts v w
  have hvUnit (i : Fin (d + 1)) : v (vB i) = Pi.single i 1 := by
    funext j
    change vB.equivFun (vB i) j = (Pi.single i 1 : Fin (d + 1) → ZMod 2) j
    simp only [Module.Basis.equivFun_self, Pi.single_apply, eq_comm (a := i) (b := j)]
  have hwUnit (j : Fin (k + 2)) : w (wB j) = Pi.single j 1 := by
    funext l
    change wB.equivFun (wB j) l = (Pi.single j 1 : Fin (k + 2) → ZMod 2) l
    simp only [Module.Basis.equivFun_self, Pi.single_apply, eq_comm (a := j) (b := l)]
  have hvB (i : Fin (d + 1)) : firstClass (x i) = vB i := v.injective ((hx i).trans (hvUnit i).symm)
  have hwB (j : Fin (k + 2)) : secondClass (y j) = wB j := w.injective ((hy j).trans (hwUnit j).symm)
  have hvBtail (i : Fin d) : vB i.succ = (hB₀ i : V) := by
    simp only [vB, Module.Basis.reindex_apply]
    rw [show (finCongr (Nat.add_comm 1 d)).symm i.succ = i.natAdd 1 from Fin.ext (by simp [Nat.add_comm])]
    exact hv0 i
  have hwBtail (j : Fin k) : wB j.succ.succ = (sB₀ j : W) := by
    simp only [wB, Module.Basis.reindex_apply]
    have he : (finCongr (Nat.add_comm 2 k)).symm j.succ.succ = j.natAdd 2 := by
      apply Fin.ext
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
      omega
    rw [he]
    exact hw0 j
  have hαx (i : Fin (d + 1)) : α (firstClass (x i)) = if i = 0 then 1 else 0 := by
    rw [hvB]
    simp only [vB, Module.Basis.reindex_apply, haB, finCongr_symm, finCongr_apply, Fin.val_cast,
      Fin.ext_iff, Fin.val_zero]
  have haₓ (i : Fin (d + 1)) (hi : i ≠ 0) : ∀ z' ∈ K, Commute (x i) z' :=
    (hChar (x i)).mp (by simp [hαx, hi])
  have hBxy (i j : Fin (k + 2)) : B (secondClass (y i)) (secondClass (y j)) = binaryAlternatingEntry 1 i.val j.val := by
    rw [hwB, hwB]
    simpa only [wB, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, Fin.val_cast] using
      hωB ((finCongr (Nat.add_comm 2 k)).symm i) ((finCongr (Nat.add_comm 2 k)).symm j)
  have hR₂ (j : Fin k) : secondClass (y j.succ.succ) ∈ B.ker := by
    rw [hwB, hwBtail]
    exact (sB₀ j).property
  have hWzero (u : W) (hu : u ∈ B.ker) (l : Fin (k + 2)) (hl : l.val < 2) : w u l = 0 := by
    let f : B.ker →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj l).comp (w.toLinearMap.comp B.ker.subtype)
    have hf : f = 0 := by
      apply sB₀.ext
      intro j
      change w (sB₀ j : W) l = 0
      rw [← hwBtail, hwUnit]
      apply Pi.single_eq_of_ne
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_succ] at this
      omega
    exact LinearMap.congr_fun hf ⟨u, hu⟩
  have hXX (g : G) : ⁅g, (z 1 : G)⁆ ∈ L := by
    rw [← commutatorElement_inv (z 1 : G) g]
    exact L.inv_mem (mem_sup_left (commutator_mem_commutator (z 1).property (mem_top g)))
  have hYY (u v : R) : ⁅(u : G), (v : G)⁆ ∈ L := hmem u v
  obtain ⟨C, T, hTx, hTy, hTz, hCoeff, hSquare, hProj⟩ := exists_noncentralFourChart_of_lifts v w x y hx hy
    z hz p hp0 hp1 hcent hz0 hzL hz1 (fun j => hCK (y j) _ (z 1).property) hYY hXX
  have ⟨g₀, hg₀⟩ : ∃ g : G, ¬ ∀ z' ∈ K, Commute g z' := by
    by_contra! hh
    exact hnc fun z' hz' => mem_center_iff.mpr fun g => (hh g z' hz').eq
  have hProj0 (i : Fin (d + 1)) (j : Fin k) : C.action i j.succ.succ 1 = 0 := by
    have hr' := (secondLayer_quotient_mem_ker_form_iff_commute e B hmem hB _).mp (hR₂ j)
    have hu := (mixed_commutator_mem_iff_centralizes_secondLayer_of_elementary (normal_card_two_le_center L hL)
      (y j.succ.succ) hCK h₂ g₀ hg₀ (mem_exponentTwoLayer_of_commute_of_noncentralCardFour K hK hL hnc)).mpr hr' (x i)
    rw [hProj, (hp _).mpr hu]
    rfl
  let u : Fin (d + 1) → R := Fin.cases ⟨(x 0) ^ 2, square_mem_exponentTwoLayer (mem_top _)⟩
    (fun i => secondCommutator (x 0) (x i.succ))
  have hU (i : Fin (d + 1)) : (C.coeff ⟨(0, i), Fin.zero_le i⟩).1 = w (secondClass (u i)) := by
    refine Fin.cases (hSquare 0) (fun i => ?_) i
    exact hCoeff ⟨(0, i.succ), Fin.zero_le _⟩ (Fin.succ_pos i)
  have hCross (i : Fin (d + 1)) (j : Fin (k + 2)) :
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
  have hNested (i : Fin (d + 1)) (j : Fin (k + 2)) :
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
  have hProjected : ElementaryRankTwoNoncentralFourProjected C := by
    intro i j
    have hBcoord (t : W) : B t (secondClass (y j)) =
        ∑ l, w t l * binaryAlternatingEntry 1 l.val j.val := by
      have hr : (∑ l, w t l • wB l) = t := by
        simpa only [w, Module.Basis.equivFun_apply] using wB.sum_repr t
      calc
        _ = B (∑ l, w t l • wB l) (secondClass (y j)) := by rw [hr]
        _ = _ := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            ← hwB, hBxy]
    have hbit' : ⁅(u i : G), (y j : G)⁆ = (z 0 : G) ^ (B (secondClass (u i)) (secondClass (y j))).val := by
      let l : L := ⟨⁅(u i : G), (y j : G)⁆, hYY (u i) (y j)⟩
      have hl : (eL l).toAdd = B (secondClass (u i)) (secondClass (y j)) := (hB _ _).symm
      have hf := hbit (eL l).toAdd
      rw [ofAdd_toAdd, eL.symm_apply_apply, hl] at hf
      exact hf
    have he := pow_binary_injective hz_ne ((hNested i j).symm.trans ((hCross i j).symm.trans hbit'))
    exact he.trans (by simpa only [hU i] using hBcoord (secondClass (u i)))
  refine ⟨d, k, by omega, by dsimp [d]; omega, r, hrd, hrk, C, ⟨?_, hProjected⟩, ⟨T⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hProj0⟩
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
    rw [hBxy, strict_binaryAlternatingEntry_one u.property] at h'
    exact hT'.symm.trans h'
  · intro q hq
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
      exact ⟨hWzero _ hker 0 (by simp), hWzero _ hker 1 (by simp)⟩
    · have he : q.val.1 = q.val.2 := q.property.antisymm (le_of_not_gt hq')
      have hqeq : q = ⟨(q.val.1, q.val.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl he.symm)
      rw [hqeq, hSquare]
      let u : R := ⟨(x q.val.1) ^ 2, square_mem_exponentTwoLayer (mem_top _)⟩
      have hker := (secondLayer_quotient_mem_ker_form_iff_commute e B hmem hB u).mpr fun t =>
        (lower_commute_square_of_centralizes_nextLayer t (x q.val.1) (hCK t) (haₓ _ hi)).symm
      exact ⟨hWzero _ hker 0 (by simp), hWzero _ hker 1 (by simp)⟩
  · intro i j
    apply pow_binary_injective hz_ne
    have hT' := T.action_eq i.succ j.succ.succ
    rw [hTx, hTy, hTz, one_bitWord_of_zero_second _ (hProj0 _ _)] at hT'
    have hg : firstClass (x i.succ) ∈ α.ker := by
      rw [hvB, hvBtail]
      exact (hB₀ i).property
    have he := hb (y j.succ.succ) (x i.succ) (hR₂ j) hg
    have hu : (⟨secondClass (y j.succ.succ), hR₂ j⟩ : B.ker) = sB₀ j :=
      Subtype.ext ((hwB _).trans (hwBtail j))
    have hv : (⟨firstClass (x i.succ), hg⟩ : α.ker) = hB₀ i :=
      Subtype.ext ((hvB _).trans (hvBtail i))
    change ((eL.symm (Multiplicative.ofAdd (b ⟨secondClass (y j.succ.succ), hR₂ j⟩
      ⟨firstClass (x i.succ), hg⟩)) : L) : G) = ⁅(y j.succ.succ : G), x i.succ⁆ at he
    rw [hu, hv, hbit, hbB] at he
    have hs : ⁅x i.succ, (y j.succ.succ : G)⁆ = ⁅(y j.succ.succ : G), x i.succ⁆ := by
      rw [← commutatorElement_inv (y j.succ.succ : G) (x i.succ)]
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_two]
      exact h₂ _ (mem_sup_left (commutator_mem_commutator (y j.succ.succ).property (mem_top _)))
    have hdiag : diagonalCommutatorPairing hrk i (Pi.single j 1) = if i.val = j.val ∧ i.val < r then 1 else 0 := by
      unfold diagonalCommutatorPairing
      by_cases hi : i.val < r
      · simp [hi, Pi.single_apply, Fin.ext_iff]
      · simp [hi]
    rw [hdiag]
    exact hT'.symm.trans (hs.trans he.symm)

/-- Every intrinsic elementary rank-two group gives a normalized chart. -/
theorem noncentralElementaryThirdLayerOrderFourRankTwo_chart_cover (G : FiniteGrp.{0}) {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasNoncentralElementaryThirdLayerOrderFourRankTwo G) :
    ∃ d k : ℕ, (d + 1) + (k + 2) + 2 = n ∧ 1 ≤ d ∧ HasElementaryRankTwoNoncentralFourChart d k G := by
  obtain ⟨d, k, hdk, hd, r, hrd, hrk, C, hC, T⟩ :=
    noncentralElementaryThirdLayerOrderFourRankTwo_projected_chart_cover G hG h
  exact ⟨d, k, hdk, hd, r, hrd, hrk, C, hC.1, T⟩

/-- The effective tail estimate for the intrinsic elementary rank-two family. -/
theorem gWith_noncentralElementaryThirdLayerOrderFourRankTwo_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralElementaryThirdLayerOrderFourRankTwo (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) :=
  gWith_elementaryRankTwoNoncentralFourChartCover_le_effective n hn _
    (fun G hG h => noncentralElementaryThirdLayerOrderFourRankTwo_chart_cover G hG h)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralElementaryThirdLayerOrderFourRankTwo_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralElementaryThirdLayerOrderFourRankTwo_le_effective

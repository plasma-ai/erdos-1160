module

public import Erdos1160.AbelianCount
public import Erdos1160.CentralCyclicThirdLayerRelatorChart
public import Erdos1160.RestrictedKernelCount
public import Erdos1160.ThirdLayerCyclicSquareRank
public import Erdos1160.TwoGroupTable
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.TwoGroupSmallThirdLayer
import all Erdos1160.TwoGroupCentralSquaresThirdLayerTwo
import Mathlib.Tactic.IntervalCases

/-!
# Finite dyadic counts for large central cyclic third layers
-/

@[expose] public section

set_option autoImplicit false

open Finset Subgroup

namespace Erdos1160

/-- The third exponent-two layer is central cyclic and has order `2 ^ s`. -/
def HasCentralCyclicThirdLayerOfOrder (s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let K := exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))
  K ≤ center G ∧ Nat.card K = 2 ^ s ∧ IsCyclic K

/-- The third exponent-two layer is central cyclic and has at least eight elements. -/
def HasCentralCyclicThirdLayerAtLeastEight (G : FiniteGrp.{0}) : Prop :=
  let K := exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))
  K ≤ center G ∧ 8 ≤ Nat.card K ∧ IsCyclic K

/-- Mark one involution, the action values, the squares and the strict commutators. -/
private def centralCyclicKernelCodeExponent (d k s : ℕ) : ℕ :=
  (k + s) + k * d + (k + s) * d + k * d.choose 2

private theorem fixed_centralCyclicThirdLayerClasses_le (d k s : ℕ) (hs₂ : 2 ≤ s) :
    gWith (fun G => Group.rank G = d ∧ HasCentralCyclicThirdLayerOfOrder s G) (2 ^ (d + k + s)) ≤
      ((k + s + 1) ^ (k + s + 1)) * 2 ^ centralCyclicKernelCodeExponent d k s := by
  classical
  let P (N G : FiniteGrp.{0}) : Prop :=
    Group.rank G = d ∧ HasCentralCyclicThirdLayerOfOrder s G ∧
      Nonempty (N ≃* exponentTwoLayer (⊤ : Subgroup G))
  let A (N : FiniteGrp.{0}) : Prop := IsAbelian N ∧ Group.rank N = k
  let B (G : FiniteGrp.{0}) : Prop := Group.rank G = d ∧ HasCentralCyclicThirdLayerOfOrder s G
  let n := 2 ^ (d + k + s)
  have hcover : gWith B n ≤ gWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (k + s) ∧ A N ∧ P N G) n := by
    apply Higman.gWith_le_of_order_cover
    intro G hG h
    let R := exponentTwoLayer (⊤ : Subgroup G)
    have hR : Nat.card R = 2 ^ (k + s) :=
      card_exponentTwoLayer_top_of_rank_order (by simpa only [n, Nat.add_assoc] using hG) h.1
    let _ : IsCyclic (exponentTwoLayer R) := h.2.2.2
    have hRank : Group.rank R = k := rank_secondLayer_eq_of_cyclic_thirdLayer h.2.1 h.2.2.1 hs₂ hR
    have hab : IsAbelian (FiniteGrp.of R) := fun a b =>
      Subtype.ext (commute_of_central_nextLayer_of_le_exponentTwoLayer h.2.1 le_rfl a b).eq
    exact ⟨FiniteGrp.of R, hR, ⟨hab, hRank⟩, h.1, h.2, ⟨MulEquiv.refl R⟩⟩
  have hcount :
      gWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (k + s) ∧ A N ∧ P N G) n ≤
        gWith A (2 ^ (k + s)) * 2 ^ centralCyclicKernelCodeExponent d k s := by
    apply gWith_by_restricted_kernel_le A P
    · intro N N' G e h
      obtain ⟨hr, ht, ⟨f⟩⟩ := h
      exact ⟨hr, ht, ⟨e.trans f⟩⟩
    · intro N hcard hA
      obtain ⟨Y, hY, hgen⟩ := Group.rank_spec N
      let e : Y ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY, hA.2])
      let y : Fin k → N := Subtype.val ∘ e.symm
      have hy : closure (Set.range y) = ⊤ := by
        change closure (Set.range ((Subtype.val : Y → N) ∘ e.symm)) = ⊤
        rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, Subtype.range_coe, hgen]
      have hchart : gWith (P N) n ≤
          gWith (fun G => ∃ c : CyclicKernelRelatorCode N d k,
            Nonempty (BinaryExtensionRelatorChart c.data G)) n := by
        apply Higman.gWith_le_of_order_cover
        intro G hG h
        have hR : Nat.card (exponentTwoLayer (⊤ : Subgroup G)) = 2 ^ (k + s) :=
          card_exponentTwoLayer_top_of_rank_order (by simpa only [n, Nat.add_assoc] using hG) h.1
        obtain ⟨eR⟩ := h.2.2
        exact exists_centralCyclicThirdLayerRelatorChart G (IsPGroup.of_card hG) h.1
          h.2.1.2.2 h.2.1.1 h.2.1.2.1 hs₂ hR eR
      have hc := hchart.trans (gWith_cyclicKernelRelatorCharts_le y hy)
      rw [hcard] at hc
      simpa only [← pow_mul, ← pow_add, centralCyclicKernelCodeExponent] using hc
  have ha : gWith A (2 ^ (k + s)) ≤ gWith IsAbelian (2 ^ (k + s)) :=
    Higman.gWith_le_of_order_cover (fun _ _ h => h.1)
  exact hcover.trans (hcount.trans (Nat.mul_le_mul_right _ (ha.trans (gWith_abelian_le (k + s)))))

/-- At a fixed generator rank the exponent is largest when the cyclic third layer
uses only three bits. -/
private def centralCyclicThirdLayerRowExponent (n d : ℕ) : ℕ :=
  let t := n - d
  Nat.clog 2 ((t + 1) ^ (t + 1)) + centralCyclicKernelCodeExponent d (t - 3) 3

private theorem fixed_centralCyclicThirdLayer_le_rowExponent {n d s : ℕ} (hds : d + s ≤ n) (hs : 3 ≤ s) :
    gWith (fun G => Group.rank G = d ∧ HasCentralCyclicThirdLayerOfOrder s G) (2 ^ n) ≤
      2 ^ centralCyclicThirdLayerRowExponent n d := by
  let t := n - d
  let k := t - s
  have hk : k + s = t := by dsimp [k, t]; omega
  have ht : t - 3 + 3 = t := by dsimp [t]; omega
  have horder : d + k + s = n := by dsimp [t, k]; omega
  have hcount := fixed_centralCyclicThirdLayerClasses_le d k s (by omega)
  rw [horder, hk] at hcount
  have hcode : centralCyclicKernelCodeExponent d k s ≤ centralCyclicKernelCodeExponent d (t - 3) 3 := by
    unfold centralCyclicKernelCodeExponent
    rw [hk, ht]
    have hkk : k ≤ t - 3 := Nat.sub_le_sub_left hs t
    exact Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right d hkk) t) _)
      (Nat.mul_le_mul_right (d.choose 2) hkk)
  calc
    _ ≤ (t + 1) ^ (t + 1) * 2 ^ centralCyclicKernelCodeExponent d k s := hcount
    _ ≤ 2 ^ Nat.clog 2 ((t + 1) ^ (t + 1)) * 2 ^ centralCyclicKernelCodeExponent d (t - 3) 3 :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_right (by decide) hcode)
    _ = _ := by rw [← pow_add]; rfl

private noncomputable def centralCyclicThirdLayerRowMaximum (n : ℕ) : ℕ :=
  (range (n + 1)).sup fun d => if d + 3 ≤ n then centralCyclicThirdLayerRowExponent n d else 0

/-- Sum the count over all actual third-layer exponents and generator ranks. -/
private theorem centralCyclicThirdLayerAtLeastEight_count_le (n : ℕ) :
    gWith HasCentralCyclicThirdLayerAtLeastEight (2 ^ n) ≤
      2 ^ (centralCyclicThirdLayerRowMaximum n + Nat.clog 2 ((n + 1) ^ 2)) := by
  classical
  let I := {i : Fin (n + 1) × Fin (n + 1) // 3 ≤ i.2.val ∧ i.1.val + i.2.val ≤ n}
  let C (i : I) (G : FiniteGrp.{0}) :=
    Group.rank G = i.val.1.val ∧ HasCentralCyclicThirdLayerOfOrder i.val.2.val G
  have hsum := Higman.gWith_le_sum_of_order_cover C (n := 2 ^ n) (P := HasCentralCyclicThirdLayerAtLeastEight)
    (fun G hG h => by
      let K := exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))
      have hdvd : Nat.card K ∣ 2 ^ n := hG ▸ card_subgroup_dvd_card K
      obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      have hs' : 2 ^ 3 ≤ 2 ^ s := hs ▸ h.2.1
      have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hs'
      have hds := rank_add_thirdLayerExponent_le hG hs
      exact ⟨⟨(⟨Group.rank G, by omega⟩, ⟨s, by omega⟩), h3, hds⟩, rfl, h.1, hs, h.2.2⟩)
  let M := centralCyclicThirdLayerRowMaximum n
  have hb (i : I) : gWith (C i) (2 ^ n) ≤ 2 ^ M := by
    have hlim : i.val.1.val + 3 ≤ n := by
      have hi := i.property
      omega
    have hmax : centralCyclicThirdLayerRowExponent n i.val.1.val ≤ M := by
      simpa only [ite_eq_left hlim, M, centralCyclicThirdLayerRowMaximum] using
        (Finset.le_sup (f := fun d => if d + 3 ≤ n then centralCyclicThirdLayerRowExponent n d else 0)
          (Finset.mem_range.mpr i.val.1.isLt))
    exact (fixed_centralCyclicThirdLayer_le_rowExponent i.property.2 i.property.1).trans
      (Nat.pow_le_pow_right (by decide) hmax)
  have hI : Fintype.card I ≤ (n + 1) ^ 2 := by
    calc
      _ = Nat.card I := Nat.card_eq_fintype_card.symm
      _ ≤ Nat.card (Fin (n + 1) × Fin (n + 1)) := Finite.card_subtype_le _
      _ = _ := by simp only [Nat.card_prod, Nat.card_fin, pow_two]
  calc
    _ ≤ ∑ i : I, gWith (C i) (2 ^ n) := hsum
    _ ≤ ∑ _i : I, 2 ^ M := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card I * 2 ^ M := by simp
    _ ≤ (n + 1) ^ 2 * 2 ^ M := Nat.mul_le_mul_right _ hI
    _ ≤ 2 ^ Nat.clog 2 ((n + 1) ^ 2) * 2 ^ M :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_comm]

/-- Every central cyclic third layer of order at least eight fits the first five
dyadic rows with twenty bits in reserve. -/
theorem centralCyclicThirdLayerAtLeastEight_count_le_finite_rows {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith HasCentralCyclicThirdLayerAtLeastEight (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 20) := by
  refine (centralCyclicThirdLayerAtLeastEight_count_le n).trans (Nat.pow_le_pow_right (by decide) ?_)
  interval_cases n <;> decide +kernel

end Erdos1160

/-- info: 'Erdos1160.centralCyclicThirdLayerAtLeastEight_count_le_finite_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralCyclicThirdLayerAtLeastEight_count_le_finite_rows

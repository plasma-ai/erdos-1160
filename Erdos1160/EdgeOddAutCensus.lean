module

public import Erdos1160.OddCenterWeightedCensus
public import Erdos1160.GeneratorTupleQuotientCover
import Erdos1160.ElementaryOddKernelQuotientCount
import Erdos1160.RestrictedKernelCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.OddHolomorphCensus
import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.GroupExtensionCount

/-! # Counting the binary matrix and odd kernel automorphism actions together -/

@[expose] public section

open Finset

namespace Erdos1160

def HasEdgeOddAutImage (d R : ℕ) (N T : FiniteGrp.{0}) : Prop :=
  (∃ f : T →* MulAut (Multiplicative (Fin d → ZMod 2)) × MulAut N, Function.Injective f) ∧ Group.rank T ≤ R

def HasEdgeOddAutCell (k v d R H : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ IsAbelian N ∧
    ∃ T : FiniteGrp.{0}, Nat.card T = v ∧ (HasEdgeOddAutImage d R N T ∧
      HasAffordableAbelianFiber k (Group.rank N) (2^H) T) ∧ Nonempty (GroupExtension N D T)

private theorem cell_le {k v d R s H : ℕ} (hk : k ≤ 2^s) :
    gWith (HasEdgeOddAutCell k v d R H) (k*v) ≤
      gWith IsAbelian k * 2^((d^2+s^2)*R+H) := by
  let B (N T : FiniteGrp.{0}) := HasEdgeOddAutImage d R N T ∧
      HasAffordableAbelianFiber k (Group.rank N) (2^H) T
  let F (N D : FiniteGrp.{0}) :=
    ∃ T : FiniteGrp.{0}, Nat.card T = v ∧ B N T ∧ Nonempty (GroupExtension N D T)
  apply gWith_by_restricted_kernel_le IsAbelian F
  · rintro N N' D e ⟨T,hT,⟨⟨⟨f,hf⟩,hR⟩,hc⟩,⟨S⟩⟩
    let j := (MulEquiv.refl (MulAut (Multiplicative (Fin d → ZMod 2)))).prodCongr (MulAut.congr e.symm)
    exact ⟨T,hT,⟨⟨⟨j.toMonoidHom.comp f,j.injective.comp hf⟩,hR⟩,
      by simpa only [Group.rank_congr e] using hc⟩,⟨changeKernel e S⟩⟩
  · intro N hN hcom
    let : CommGroup N := { (inferInstance : Group N) with mul_comm := hcom }
    let V := Multiplicative (Fin d → ZMod 2)
    let A := MulAut V × MulAut N
    let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
    let : Finite (MulAut V) := Finite.of_injective (fun f : MulAut V => (f : V → V)) DFunLike.coe_injective
    have hV : Nat.card (MulAut V) ≤ 2^(d^2) := by
      apply (card_mulAut_le_card_pow_rank V).trans
      have hc : Nat.card V = 2^d := by
        change Nat.card (Fin d → ZMod 2) = _
        rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
      rw [hc,show Group.rank V = d from rank_binary_coordinates _,← pow_mul,← pow_two]
    have hr : Group.rank N ≤ s := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      have h₁ := (rank_le_prime_factor_length N).trans (factors_le_log_bits Nat.card_pos)
      exact ((Nat.pow_le_pow_right (by decide) h₁).trans (Nat.log2_self_le Nat.card_pos.ne')).trans (hN ▸ hk)
    have hA : Nat.card A ≤ 2^(d^2+s^2) := by
      rw [show Nat.card A = Nat.card (MulAut V)*Nat.card (MulAut N) from Nat.card_prod ..,pow_add]
      apply Nat.mul_le_mul hV
      apply (card_mulAut_le_card_pow_rank N).trans
      rw [hN, pow_two, pow_mul]
      exact (Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) hr)
    have hQ : gWith (B N) v ≤ 2^((d^2+s^2)*R) := by
      apply (Higman.gWith_le_of_order_cover (Q := HasEdgeOddAutImage d R N) (fun _ _ h => h.1)).trans
      apply (gWith_of_embeds_rank_le A v R).trans
      rw [pow_mul]
      exact Nat.pow_le_pow_left hA _
    apply (gWith_fixedKernel_by_restricted_quotient_le N (B N) v (k*v) (2^H) ?_).trans
    · rw [pow_add 2 ((d^2+s^2)*R)]
      exact Nat.mul_le_mul_right _ hQ
    · rintro T hT ⟨_,hraw | ⟨p,u,hp,P,hP,hcop,hcap⟩⟩
      · have h := gWith_extension_le N T
        rw [hN,hT] at h
        have hAut := card_mulAut_le_card_pow_rank N
        rw [hN] at hAut
        rw [hT,pow_add,pow_mul] at hraw
        exact h.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hAut _)).trans hraw)
      · let : Fact p.Prime := ⟨hp⟩
        have h := gWith_abelian_kernel_extension_le_rank_and_sylow N T P hP (by rwa [hN])
        rw [hN,hT] at h
        exact h.trans hcap

/-- Varying the kernel order and binary dimension leaves the automorphism and extension costs explicit. -/
def HasEdgeOddAutTerminal (a q R H : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ k ∈ q.divisors, ∃ d ≤ a, HasEdgeOddAutCell k (Nat.card D/k) d R H D

theorem gWith_edgeOddAutTerminal_le {a q s R n H : ℕ} (hqn : q ∣ n) (hq : q ≤ 2^s) :
    gWith (HasEdgeOddAutTerminal a q R H) n ≤ 2^(a+3*s+(a^2+s^2)*R+H) := by
  classical
  by_cases hqpos : q=0
  · have hc (D : FiniteGrp.{0}) : ¬ HasEdgeOddAutTerminal a q R H D := by simp [HasEdgeOddAutTerminal,hqpos]
    simp [gWith,hc]
  let C (i : q.divisors × Fin (a+1)) := HasEdgeOddAutCell i.1.val (n / i.1.val) i.2.val R H
  have hrow (i : q.divisors × Fin (a+1)) : gWith (C i) n ≤ 2^(2*s+((a^2+s^2)*R+H)) := by
    have hkn := (Nat.mem_divisors.mp i.1.property).1
    have hk := (Nat.le_of_dvd (Nat.pos_of_ne_zero hqpos) hkn).trans hq
    have h := cell_le (v:=n/i.1.val) (d:=i.2.val) (R:=R) (H:=H) hk
    rw [Nat.mul_div_cancel' (hkn.trans hqn)] at h
    apply h.trans
    rw [pow_add 2 (2*s)]
    apply Nat.mul_le_mul
    · rw [Nat.mul_comm 2 s,pow_mul]
      exact (gWith_abelian_le_sq _).trans (Nat.pow_le_pow_left hk _)
    · exact Nat.pow_le_pow_right (by decide) (by gcongr; omega)
  have hdiv : q.divisors.card ≤ q := by
    have hs : q.divisors ⊆ Icc 1 q := by
      intro k hk
      have h := (Nat.mem_divisors.mp hk).1
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hqpos),Nat.le_of_dvd (Nat.pos_of_ne_zero hqpos) h⟩
    simpa using card_le_card hs
  calc
    _ ≤ ∑ i, gWith (C i) n := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro D hD ⟨k,hk,d,hd,h⟩
      exact ⟨(⟨k,hk⟩,⟨d,by omega⟩),by simpa only [C,hD] using h⟩
    _ ≤ ∑ _ : q.divisors × Fin (a+1), 2^(2*s+((a^2+s^2)*R+H)) := sum_le_sum fun i _ => hrow i
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,nsmul_eq_mul]
      have h := Nat.mul_le_mul (Nat.mul_le_mul (hdiv.trans hq) (Nat.lt_two_pow_self (n:=a))) (le_refl (2^(2*s+((a^2+s^2)*R+H))))
      apply h.trans_eq
      simp only [← pow_add]
      congr 1
      omega

end Erdos1160

/-- info: 'Erdos1160.gWith_edgeOddAutTerminal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_edgeOddAutTerminal_le

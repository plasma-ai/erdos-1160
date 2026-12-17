module

public import Erdos1160.SeedFourteenSharedLineRows
public import Erdos1160.CentralizingInvolutionCosetDegree
public import Erdos1160.CrossSylowAction
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem gWith_order9900_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 9900 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 9900 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 9900))
      rw [hG] at h
      omega
    let P : Sylow 5 G := default
    obtain ⟨hP,hI⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 396) hG (by decide)
    obtain ⟨hr,hpos,hm,hfac⟩ := cross_sylow_count P (by rw [hG]; decide) hns hI
    rw [hG] at hfac
    have hchoices : ∀ r ∈ (396 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 5] → (r ≤ 32 → 9900 ∣ r.factorial) →
        ¬ (396 / r).Coprime ((5 ^ 2 - 1) * (5 ^ 2 - 5)) → r = 11 ∨ r = 66 := by decide +kernel
    have hc := hchoices _ hr hpos hm (fun _ => hfac) (actual_prime_square_normalizer_not_coprime P hP hI hns)
    obtain ⟨H,hH,hi,hfacH,b,hb,hbpos,hbmod,k,hk,hlo,hlim,hflag⟩ := exists_shared_line_normalizer
      (p := 5) (n := 9900) (m := 396) Nat.prime_five hG (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have htab : ∀ d ∈ (396 : ℕ).divisors, 1 < d → (d ≤ 32 → 9900 ∣ d.factorial) →
        ∀ b ∈ (396 / d).divisors, 1 < b → b ≡ 1 [MOD 5] →
        ∀ k ∈ Finset.range (d + 1), d % 5 ≤ k → k * (b * (k - 1) + 1 - k) ≤ d →
          (d * b = 11 * k ∨ d * b = 66 * k) → d = 11 ∨ d = 22 ∨ d = 33 := by decide +kernel
    have hd := htab _ (Nat.mem_divisors.mpr ⟨hi,by decide⟩) (H.one_lt_index_of_ne_top hH) (fun _ => hfacH)
      _ hb hbpos hbmod _ (Finset.mem_range.mpr (by omega)) hlo hlim
      (hc.elim (fun h => Or.inl (h ▸ hflag)) (fun h => Or.inr (h ▸ hflag)))
    have h₁₁ (P : Sylow 11 G) := actual_incidence_conditions 3 (by decide : 2 < 9900) hG
      (by decide : 9900 = 11 * 900) (by decide) hns P
    have hodd : ∀ r ∈ (900 : ℕ).divisors, primeSylowIncidenceConditions 3 9900 11 r → ¬2 ∣ r := by decide +kernel
    obtain ⟨Q,t,ht,hcent⟩ := exists_centralizing_involution_of_odd_prime_sylow_count hns
      (hG ▸ (by decide : 2 ∣ 9900)) (fun Q => (h₁₁ Q).1) (hodd _ (h₁₁ default).2.2.1 (h₁₁ default).2.2.2)
    have hcard : Nat.card H = 9900 / H.index := by
      rw [← hG,← H.card_mul_index,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
    have hn : H.index ∈ ({11,22,33} : Finset ℕ) := by rcases hd with h | h | h <;> simp [h]
    have hsieve : ∀ d ∈ ({11,22,33} : Finset ℕ), ¬11 ∣ 9900 / d ∧
        ∀ f ∈ Finset.range d, 11 ∣ f → ¬f ≡ d [MOD 4] := by decide +kernel
    exact false_of_centralizing_involution_coset_degree (hG ▸ (by decide : 2 < 9900)) Q (h₁₁ Q).1 t ht hcent
      H hH (hcard ▸ (hsieve _ hn).1) (hsieve _ hn).2
  simp [gWith,he]

end Erdos1160.SeedFourteen

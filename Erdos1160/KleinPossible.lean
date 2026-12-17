module

public import Erdos1160.KleinArithmetic
import all Erdos1160.InvolutionDegreeRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Three signed degrees and three traces for groups of order four times an odd integer -/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows

namespace Erdos1160.Klein

def Possible (keep : ℕ → ℕ → Bool) (m : ℕ) : Prop :=
  ∃ k ∈ m.divisors, ∃ h ∈ k.divisors, ∃ a b c x y z : ℤ,
    Entry m k a x ∧ Entry m k b y ∧ Entry m k c z ∧
    keep k a.natAbs = true ∧ keep k b.natAbs = true ∧ keep k c.natAbs = true ∧
    a + b + c = -1 ∧ x + y + z = 3 ∧
    (a ≠ b → a ≠ c → b ≠ c → x = 1 ∧ y = 1 ∧ z = 1) ∧
    (a.natAbs = 3 ∨ b.natAbs = 3 ∨ c.natAbs = 3 → h = k) ∧
    (4 : ℤ) * m + weight m a x + weight m b y + weight m c z = 32 * k * (h : ℤ) ^ 2

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

set_option maxHeartbeats 1400000 in
theorem possible_of_simple {m : ℕ} (hm : 1 < m) (ho : ¬ 2 ∣ m) (hG : Nat.card G = 4 * m)
    (hns : ¬ Group.IsSolvable G) (keep : ℕ → ℕ → Bool)
    (hkeep : ∀ (P : Sylow 2 G) (t : G) (K : Subgroup G) (h : ℕ), Section P t K h →
      ∀ χ : Irr G, χ ≠ Irr.one → 0 < fixedRank χ K.subtype →
        keep (Nat.card K) χ.degreeNat = true) : Possible keep m := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.arbitrary _
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) hG ho
  obtain ⟨t, K, h, S, inst, hpairs⟩ := exists_section P hP (hi.symm ▸ hm)
  let k := Nat.card K
  let u := Nat.card (ConjClasses.mk t).carrier
  have hk : 0 < k := Nat.card_pos
  have hku : u * k = m := by
    have h := ConjClasses.nat_card_carrier_mul_card_centralizer t
    rw [S.centralizer_card, hG] at h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    rw [← h]
    unfold u k
    ring
  have hu : u = m / k := by rw [← hku, Nat.mul_div_cancel _ hk]
  have ht : t ^ 2 = 1 := by simpa [S.order] using pow_orderOf_eq_one t
  have hne : t ≠ 1 := by intro h; have := S.order; simp [h] at this
  choose b hb using S.average
  choose f hf _ _ _ using fun χ : Irr G => involution_character_value hns χ t ht
  obtain ⟨he, hc₁, hn, hd, htr, hsq⟩ := S.moments hpairs b f hb hf
  obtain ⟨T, hT, hmem, hs, hsum⟩ := three_support b Irr.one he hn
  have hc (x : G) : column b x = 4 ∨ column b x = 0 := by
    rw [column, S.indicator b hb]
    split <;> simp
  have hdvd := column_dvd hc hG
  have hB : ∑ ψ, f ψ ^ 2 = 4 * (k : ℤ) := by
    have h := Irr.second_orthogonality t t
    rw [ite_eq_left (IsConj.refl t), S.centralizer_card] at h
    simp only [hf, map_intCast, ← sq] at h
    exact_mod_cast h
  have h₂ : 2 ∣ Nat.card G := by rw [hG]; exact dvd_mul_of_dvd_left (by decide) _
  let r := signedDegree b
  let w (χ : Irr G) := b χ * f χ
  have ha (χ : Irr G) (hm : χ ∈ T) := degree_bounds hns h₂ χ ((hmem χ).mp hm).1
  have hv (χ : Irr G) (hχ : χ ∈ T) :
      Entry m k (r χ) (w χ) ∧ (r χ).natAbs = χ.degreeNat ∧
      weight m (r χ) (w χ) = momentWeight (Nat.card G) χ.degreeNat (f χ) * b χ := by
    rw [hG]
    have hi := value_of_congruence (p := 1) hns t ht hne χ ((hmem χ).mp hχ).1 (hf χ) (by simp)
    rw [show Nat.card (ConjClasses.mk t).carrier = m / k from hu] at hi
    exact entry_of_degree (hs χ hχ) (ha χ hχ).1 ((ha χ hχ).2.1.trans_eq hG) (hdvd χ) hi
      ((single_le_sum (fun i _ => sq_nonneg (f i)) (mem_univ χ)).trans_eq hB)
  have hkeep' (χ : Irr G) (hχ : χ ∈ T) : keep k (r χ).natAbs = true := by
    rw [(hv χ hχ).2.1]
    exact hkeep P t K h S χ ((hmem χ).mp hχ).1 (S.positive_rank χ (by
      rw [hb]; exact Int.cast_ne_zero.mpr ((hmem χ).mp hχ).2))
  have hthree (χ : Irr G) (hχ : χ ∈ T) (h₃ : (r χ).natAbs = 3) : h = k := by
    rw [(hv χ hχ).2.1] at h₃
    apply S.three hns χ ((hmem χ).mp hχ).1 h₃
    · have hi := value_of_congruence (p := 1) hns t ht hne χ ((hmem χ).mp hχ).1 (hf χ) (by simp)
      obtain ⟨hl, hh, hmod, _⟩ := hi
      rw [hf, show f χ = -1 by omega]
      norm_num
    · rw [hb]
      exact Int.cast_ne_zero.mpr ((hmem χ).mp hχ).2
  obtain ⟨A, B, D, hAB, hAD, hBD, hset⟩ := card_eq_three.mp hT
  have hA : A ∈ T := by simp [hset]
  have hB' : B ∈ T := by simp [hset]
  have hD : D ∈ T := by simp [hset]
  have hex (v : Irr G → ℤ) : ∑ x, v x * b x =
      v Irr.one + v A * b A + v B * b B + v D * b D := by
    rw [hsum, hset, sum_insert (by simp [hAB, hAD]), sum_pair hBD]
    ring
  have h₁ : (Irr.one : Irr G).degreeNat = 1 := by
    exact_mod_cast (Irr.one : Irr G).degreeNat_spec.symm.trans (Irr.one_apply 1)
  have hf₁ : f Irr.one = 1 := by exact_mod_cast (hf Irr.one).symm.trans (Irr.one_apply _)
  refine ⟨k, Nat.mem_divisors.mpr ⟨dvd_of_mul_left_eq _ hku, by omega⟩,
    h, Nat.mem_divisors.mpr ⟨S.divides, hk.ne'⟩, r A, r B, r D, w A, w B, w D,
    (hv A hA).1, (hv B hB').1, (hv D hD).1,
    hkeep' A hA, hkeep' B hB', hkeep' D hD, ?_, ?_, ?_, ?_, ?_⟩
  · have he' := hex fun χ => (χ.degreeNat : ℤ)
    simp only [signedDegree, mul_comm (b _) _] at hd
    rw [he', h₁] at hd
    unfold r signedDegree
    push_cast at hd
    linarith
  · have he' := hex f
    simp only [mul_comm (b _) _] at htr
    rw [he', hf₁] at htr
    unfold w
    linarith
  · intro hab had hbd
    have hinj : Set.InjOn r T := by
      intro x hx y hy
      simp only [hset, mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> grind
    have hd' := S.distinct hG ho b f hb hf he hc₁ T hT hmem hs (fun χ hχ => (ha χ hχ).1)
      (fun χ hχ => (hv χ hχ).1.trace_odd ho) hinj
    exact ⟨hd' A hA, hd' B hB', hd' D hD⟩
  · rintro (h | h | h)
    · exact hthree A hA h
    · exact hthree B hB' h
    · exact hthree D hD h
  · rw [(hv A hA).2.2, (hv B hB').2.2, (hv D hD).2.2]
    rw [hex (fun χ => momentWeight (Nat.card G) χ.degreeNat (f χ)), h₁, hf₁,
      show momentWeight (Nat.card G) 1 1 = (4 : ℤ) * m by rw [hG]; simp [momentWeight]] at hsq
    exact hsq

end Erdos1160.Klein

module

public import Erdos1160.OddParts
public import Erdos1160.SolvableChiefFactorRecurrence

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OddThreeCoreSquareRemainder
import Erdos1160.SolvableChiefFactor
import OddOrder.FeitThompson

/-!
# Counting extensions by an arbitrary odd kernel

Removing a minimal normal subgroup of the kernel reduces the odd part
of the group order. The Sylow restriction in the chief factor bound
therefore costs only a power of the odd part.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- A quotient in the family `P` with an odd kernel. -/
def HasOddKernelOver (P : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, P Q ∧ ∃ f : E →* Q, Function.Surjective f ∧ Odd (Nat.card f.ker)

private theorem odd_kernel_step (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → P F → P E) {n : ℕ} (hn : 0 < n) :
    gWith (HasOddKernelOver P) n ≤ gWith P n +
      ∑ d ∈ n.divisors.filter IsPrimePow,
        let q := n / d
        gWith (fun E => HasOddKernelOver P E ∧ Odd (n / Nat.card E)) q *
          (q * d ^ (q.factorization d.minFac + 1).choose 2) := by
  let B (E : FiniteGrp.{0}) := HasOddKernelOver P E ∧ ¬ P E
  let A (E : FiniteGrp.{0}) := HasOddKernelOver P E ∧ Odd (n / Nat.card E)
  refine (gWith_le_add_of_order_cover (Q := P) (R := B) ?_).trans (Nat.add_le_add_left ?_ _)
  · intro E _ h
    by_cases hE : P E
    · exact Or.inl hE
    · exact Or.inr ⟨h, hE⟩
  refine gWith_le_sum_elementary_chief_factors_of_cover B A n hn ?_
  rintro E hE ⟨⟨Q, hQ, f, hf, ho⟩, hnot⟩
  have hk : f.ker ≠ ⊥ := by
    intro he
    exact hnot (hP E Q (MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp he, hf⟩) hQ)
  let : Group.IsSolvable f.ker := OddOrder.feitThompson ho
  obtain ⟨N, p, r, hN, hle, _, hmin, hp, hr, hcard, he⟩ :=
    exists_minimal_normal_elementary_abelian f.ker hk
  let : N.Normal := hN
  let g := QuotientGroup.lift N f hle
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨QuotientGroup.mk' N x, rfl⟩
  have hker : f.ker.map (QuotientGroup.mk' N) = g.ker := by
    ext y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    constructor
    · rintro ⟨z, hz, heq⟩
      rw [← heq]
      exact hz
    · exact fun hx => ⟨x, hx, rfl⟩
  have hodd : Odd (Nat.card g.ker) := by
    rw [← hker]
    exact ho.of_dvd_nat (Subgroup.card_map_dvd _ _)
  refine ⟨N, p, r, hN, hp, hr, hcard, he, hmin, ⟨Q, hQ, g, hg, hodd⟩, ?_⟩
  change Odd (n / Nat.card (E ⧸ N))
  have hncard := N.card_eq_card_quotient_mul_card_subgroup
  rw [← hE, hncard, Nat.mul_div_cancel_left _ Nat.card_pos]
  exact ho.of_dvd_nat (Subgroup.card_dvd_of_le hle)

private theorem odd_kernel_cost {m t n d : ℕ} (hn : 0 < n) (hm : n ≤ 2 ^ m)
    (ht : oddPart n ≤ 2 ^ t) (hd : d ∈ n.divisors.filter IsPrimePow) (ho : Odd d) :
    2 * oddPart (n / d) ≤ oddPart n ∧
      (n / d) * d ^ ((n / d).factorization d.minFac + 1).choose 2 ≤
        2 ^ (m + t * (t + 1) ^ 2) := by
  obtain ⟨hdn, hd⟩ := mem_filter.mp hd
  have he : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdn)
  have hp : d.minFac.Prime := Nat.minFac_prime hd.ne_one
  have hpodd := ho.of_dvd_nat (Nat.minFac_dvd d)
  have hpos : 0 < n / d :=
    Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hdn)) hn
  have hmul : d * oddPart (n / d) = oddPart n := by
    have h := Nat.ordCompl_mul d (n / d) 2
    rw [he, (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
      (Or.inr ho.not_two_dvd_nat)] at h
    exact h.symm
  have htwo : 2 ≤ d := hd.one_lt
  have hdle : d ≤ 2 ^ t :=
    (Nat.le_mul_of_pos_right _ (odd_oddPart hpos.ne').pos).trans (hmul.trans_le ht)
  have hm' := (Nat.mul_le_mul_right (oddPart (n / d)) htwo).trans_eq hmul
  have hfac : (n / d).factorization d.minFac ≤ t := by
    let k := (n / d).factorization d.minFac
    have hdv : d.minFac ^ k ∣ oddPart (n / d) := by
      apply ((Nat.coprime_two_right.mpr (hpodd.pow (n := k))).pow_right
        ((n / d).factorization 2)).dvd_of_dvd_mul_left
      rw [two_pow_mul_oddPart]
      exact (hp.pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl
    have hle : 2 ^ k ≤ 2 ^ t :=
      ((Nat.pow_le_pow_left hp.two_le k).trans
        (Nat.le_of_dvd (odd_oddPart hpos.ne').pos hdv)).trans (by omega)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  refine ⟨hm', ?_⟩
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul ((Nat.div_le_self n d).trans hm)
    ((Nat.pow_le_pow_left hdle _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _)
      ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hfac) 2))))

/-- If at most `B` quotient types occur at each order, allowing an arbitrary odd
kernel costs at most `2m + t(t+1)² + 1` bits per binary digit of the odd part. -/
theorem gWith_odd_kernel_le (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → P F → P E) {m t B : ℕ}
    (hB : ∀ k : ℕ, 0 < k → k ≤ 2 ^ m → oddPart k ≤ 2 ^ t → gWith P k ≤ B)
    {n : ℕ} (hn : 0 < n) (hm : n ≤ 2 ^ m) (ht : oddPart n ≤ 2 ^ t) :
    gWith (HasOddKernelOver P) n ≤ B * 2 ^ ((2 * m + t * (t + 1) ^ 2 + 1) * t) := by
  classical
  let c := m + t * (t + 1) ^ 2
  let b := 2 * m + t * (t + 1) ^ 2 + 1
  suffices h : ∀ j n : ℕ, 0 < n → n ≤ 2 ^ m → oddPart n ≤ 2 ^ j → j ≤ t →
      gWith (HasOddKernelOver P) n ≤ B * 2 ^ (b * j) from h t n hn hm ht le_rfl
  intro j
  induction j with
  | zero =>
    intro k hk hkm hj _
    rw [pow_zero] at hj
    rw [Nat.mul_zero, pow_zero, mul_one]
    refine le_trans (Higman.gWith_le_of_order_cover ?_) (hB k hk hkm (by
      exact hj.trans (Nat.one_le_two_pow (n := t))))
    rintro E hE ⟨Q, hQ, f, hf, ho⟩
    have hd : Nat.card f.ker ∣ oddPart k := by
      apply ((Nat.coprime_two_right.mpr ho).pow_right (k.factorization 2)).dvd_of_dvd_mul_left
      rw [two_pow_mul_oddPart, ← hE]
      exact f.ker.card_subgroup_dvd_card
    have hc := (Nat.le_of_dvd (odd_oddPart hk.ne').pos hd).trans hj
    have hker := f.ker.eq_bot_of_card_eq (le_antisymm hc Nat.card_pos)
    exact hP E Q (MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp hker, hf⟩) hQ
  | succ j ih =>
    intro k hk hkm hj hjt
    let A (E : FiniteGrp.{0}) := HasOddKernelOver P E ∧ Odd (k / Nat.card E)
    let D := k.divisors.filter IsPrimePow
    let cost (d : ℕ) := (k / d) * d ^ ((k / d).factorization d.minFac + 1).choose 2
    have hkt := hj.trans (Nat.pow_le_pow_right (by decide) hjt)
    have hterm (d : ℕ) (hd : d ∈ D) :
        gWith A (k / d) * cost d ≤ B * 2 ^ (b * j) * 2 ^ c := by
      have hdv := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
      have hq : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hdv) (Nat.pos_of_dvd_of_pos hdv hk)
      have hdiv : k / (k / d) = d := Nat.div_eq_of_eq_mul_left hq (Nat.mul_div_cancel' hdv).symm
      by_cases ho : Odd d
      · obtain ⟨hdrop, hcost⟩ := odd_kernel_cost hk hkm hkt hd ho
        rw [pow_succ'] at hj
        have hqj := Nat.le_of_mul_le_mul_left (hdrop.trans hj) (by decide : 0 < 2)
        exact Nat.mul_le_mul ((Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans
          (ih (k / d) hq ((Nat.div_le_self _ _).trans hkm) hqj (by omega))) hcost
      · have hz : gWith A (k / d) = 0 := by
          change (classesWith _ _).ncard = 0
          rw [Set.ncard_eq_zero (classesWith_finite _ _)]
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro _ ⟨E, ⟨hE, _, hodd⟩, rfl⟩
          rw [hE, hdiv] at hodd
          exact ho hodd
        rw [hz, zero_mul]
        exact Nat.zero_le _
    have hsum : ∑ d ∈ D, gWith A (k / d) * cost d ≤ B * 2 ^ (b * j + c + m) := by
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, smul_eq_mul]
      have hcard : D.card ≤ 2 ^ m := (card_filter_le _ _).trans
        ((Nat.card_divisors_le_self k).trans hkm)
      refine (Nat.mul_le_mul_right _ hcard).trans_eq ?_
      rw [pow_add, pow_add]
      ring
    have hone : B ≤ B * 2 ^ (b * j + c + m) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    refine (odd_kernel_step P hP hk).trans ((Nat.add_le_add
      ((hB k hk hkm hkt).trans hone) hsum).trans_eq ?_)
    rw [show b * (j + 1) = b * j + c + m + 1 by unfold b c; ring, pow_succ]
    ring

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_kernel_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_kernel_le

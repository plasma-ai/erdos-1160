module

public import Erdos1160.PrimeSquareSylowTransfer

import Erdos1160.CoprimeSylowAutomorphismProduct
import Erdos1160.OrderEightMixedPrimeBounds
import Erdos1160.OrderThirtySix
import Erdos1160.OrderTwelve
import Erdos1160.PrimeSquareAutOrder

/-!
# Mixed prime-square orders with two possible Sylow counts

For orders 1400, 1452, and 1764, the large Sylow subgroup is normal or self-normalizing.
In the second case, transfer gives a normal complement. The other action is
counted after normalizing the restriction to a Sylow subgroup.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem split_le_of_normalized_sylow_product (N Q : FiniteGrp.{0})
    (n : ℕ) {p : ℕ} [Fact p.Prime] (P : Sylow p Q) (T : Sylow p (MulAut N)) :
    gWith (HasSplitPresentation N Q) n ≤
      Nat.card T ^ (Nat.card Q).factorization p *
        Nat.card (MulAut N) ^ (∑ q ∈ (Nat.card Q).primeFactors.erase p, (Nat.card Q).factorization q) := by
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let A := {φ : Q →* MulAut N // ∀ x : P, φ x ∈ T}
  let : Finite A := Finite.of_injective (fun f : A => (f.val : Q → MulAut N))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  apply gWith_split_le_of_representatives
  refine ⟨A, inferInstance, Subtype.val, card_sylow_normalized_actions_le P T, ?_⟩
  intro φ
  obtain ⟨e, he⟩ := exists_conj_normalized_sylow_action P T φ
  let ψ := (MulAut.conj e).toMonoidHom.comp φ
  exact ⟨⟨ψ, he⟩, ⟨SemidirectProduct.congr' (φ₁ := φ) e (MulEquiv.refl Q)⟩⟩

private theorem g_prime_sq_mixed_transfer_le {p m B : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hcop : p.Coprime m)
    (hcounts : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD p] → d.val = 1 ∨ d.val = m)
    (hnormal : ∀ N Q : FiniteGrp.{0}, Nat.card N = p ^ 2 → Nat.card Q = m →
      gWith (HasSplitPresentation N Q) (p ^ 2 * m) ≤ B)
    (hAut : ∀ N : FiniteGrp.{0}, Nat.card N = m → ∀ S : Sylow p (MulAut N), Nat.card S ≤ 1) :
    g (p ^ 2 * m) ≤ 2 * (g m * (B + 1)) := by
  let n := p ^ 2 * m
  let A := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = p ^ 2 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = m ∧ True ∧ HasSplitPresentation N Q E) n
  let C := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = m ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = p ^ 2 ∧ True ∧ HasSplitPresentation N Q E) n
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = n} ⊆ A ∪ C := by
    rintro _ ⟨G, hG, rfl⟩
    have hcases (d : ℕ) (hd : d ∣ m) (he : d ≡ 1 [MOD p]) : d = 1 ∨ d = m :=
      hcounts ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd he
    rcases split_prime_sq_mul_of_sylow_count_eq_one_or_index hcop hcases G hG with
      ⟨N, Q, hN, hQ, hs⟩ | ⟨N, Q, hN, hQ, hs⟩
    · exact Or.inl ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hs⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hs⟩, rfl⟩
  have hA : A.ncard ≤ g (p ^ 2) * (g m * B) :=
    gWith_split_le_of_kernel_and_complement_bounds (p ^ 2) m n B (fun _ => True)
      (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => hnormal N Q hN hQ)
  have hC : C.ncard ≤ g m * (g (p ^ 2) * 1) := by
    apply gWith_split_le_of_kernel_and_complement_bounds m (p ^ 2) n 1 (fun _ => True)
      (fun _ _ _ _ => trivial)
    intro N Q hN hQ _
    let S : Sylow p (MulAut N) := default
    simpa only [one_pow] using gWith_split_le_of_sylow_aut N Q n 1 2
      (IsPGroup.of_card (n := 2) hQ) (rank_le_of_card_prime_pow Q (Fact.out : p.Prime) hQ)
      S (hAut N hN S) (by decide)
  have hpSq := g_prime_sq (Fact.out : p.Prime)
  calc
    _ ≤ (A ∪ C).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + C.ncard := Set.ncard_union_le _ _
    _ ≤ g (p ^ 2) * (g m * B) + g m * (g (p ^ 2) * 1) := Nat.add_le_add hA hC
    _ = 2 * (g m * (B + 1)) := by rw [hpSq, Nat.mul_add, Nat.mul_add]; omega

private theorem g_prime_sq_mixed_transfer_le_of_linear_caps {p q m B : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (hm : 0 < m) (hcop : p.Coprime m)
    (hcounts : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD p] → d.val = 1 ∨ d.val = m)
    (hCost : (q ^ ((p ^ 2 - 1) * (p ^ 2 - p)).factorization q) ^ m.factorization q *
      ((p ^ 2 - 1) * (p ^ 2 - p)) ^ (∑ r ∈ m.primeFactors.erase q, m.factorization r) ≤ B)
    (hReverse : (∏ r ∈ m.primeFactors, sylowLinearBound p r (m.factorization r)) ≤ 1) :
    g (p ^ 2 * m) ≤ 2 * (g m * (B + 1)) := by
  apply g_prime_sq_mixed_transfer_le hm hcop hcounts
  · intro N Q hN hQ
    let P : Sylow q Q := default
    let T : Sylow q (MulAut N) := default
    have hp : p.Prime := Fact.out
    have hp2 : p < p ^ 2 := by
      simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
    have hApos : 0 < (p ^ 2 - 1) * (p ^ 2 - p) :=
      Nat.mul_pos (Nat.sub_pos_of_lt (hp.one_lt.trans hp2)) (Nat.sub_pos_of_lt hp2)
    have hA := Nat.le_of_dvd hApos (card_mulAut_prime_square_dvd hp hN)
    have hT := Nat.le_of_dvd (Nat.pow_pos (Fact.out : q.Prime).pos)
      (card_sylow_mulAut_prime_square_dvd hp hN T)
    have h := split_le_of_normalized_sylow_product N Q (p ^ 2 * m) P T
    rw [hQ] at h
    exact h.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left hT _) (Nat.pow_le_pow_left hA _)).trans hCost)
  · intro N hN S
    have h := card_sylow_mulAut_le_prod_linear_of_not_dvd_card
      (hN ▸ (Fact.out : p.Prime).coprime_iff_not_dvd.mp hcop) S
    rw [hN] at h
    exact h.trans hReverse

/-- There are at most 408,944,666 isomorphism classes of order 1400. -/
theorem g_order1400_le : g 1400 ≤ 408944666 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := g_prime_sq_mixed_transfer_le_of_linear_caps (p := 5) (q := 2) (m := 56) (B := 32 ^ 3 * 480)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ g_fifty_six_le_thirteen))

/-- There are at most 47,308,814 isomorphism classes of order 1452. -/
theorem g_order1452_le : g 1452 ≤ 47308814 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := g_prime_sq_mixed_transfer_le_of_linear_caps (p := 11) (q := 2) (m := 12) (B := 16 ^ 2 * 13200)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ g_twelve_le_seven))

/-- There are at most 32,920,473,700 isomorphism classes of order 1764. -/
theorem g_order1764_le : g 1764 ≤ 32920473700 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have h := g_prime_sq_mixed_transfer_le_of_linear_caps (p := 7) (q := 3) (m := 36) (B := 9 ^ 2 * 2016 ^ 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ g_thirty_six_le_fifty))

end Erdos1160

/-- info: 'Erdos1160.g_order1400_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1400_le

/-- info: 'Erdos1160.g_order1452_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1452_le

/-- info: 'Erdos1160.g_order1764_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1764_le

module

public import Erdos1160.RankFourCentralQuotientChains

/-!
# A central elementary order-four step among rank-four groups of order 512

Either the group has such a subgroup in its Frattini subgroup, or it
first has a central index-two kernel and the quotient has such a subgroup.
The two cases share the same marked order-64 quotient allowance.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- An elementary abelian subgroup of order four in the central Frattini subgroup. -/
def HasCentralElementaryFrattiniFour (G : FiniteGrp.{0}) : Prop :=
  ∃ K : Subgroup G, Nat.card K = 4 ∧ K ≤ center G ∧
    (∀ x ∈ K, x ^ 2 = 1) ∧ K ≤ frattini G

/-- A central elementary order-four Frattini step occurs within the last
two central quotients. -/
def HasRankFourMixedCentralDescent (G : FiniteGrp.{0}) : Prop :=
  Group.rank G = 4 ∧ (HasCentralElementaryFrattiniFour G ∨
    ∃ H : FiniteGrp.{0}, HasCentralElementaryFrattiniQuotient 1 G H ∧
      HasCentralElementaryFrattiniFour H)

private theorem rank_four_quotient_of_central_elementary_subgroup
    (r a : ℕ) (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ (a + r))
    (hr : Group.rank G = 4) (K : Subgroup G) (hcard : Nat.card K = 2 ^ r)
    (hcent : K ≤ center G) (hsq : ∀ x ∈ K, x ^ 2 = 1) (hΦ : K ≤ frattini G) :
    ∃ H : FiniteGrp.{0}, Nat.card H = 2 ^ a ∧ Group.rank H = 4 ∧
      HasCentralElementaryFrattiniQuotient r G H := by
  let : K.Normal := normal_of_le_center hcent
  let H := FiniteGrp.of (G ⧸ K)
  have hH : Nat.card H = 2 ^ a := by
    have h := K.card_eq_card_quotient_mul_card_subgroup
    rw [hG, hcard, pow_add] at h
    exact (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos r) h).symm
  have hrH : Group.rank H = 4 := (rank_eq_rank_quotient_of_le_frattini K hΦ).symm.trans hr
  exact ⟨H, hH, hrH, central_elementary_frattini_quotient_of_subgroup G K hcent r hcard hsq hΦ⟩

private theorem rank_four_frattini_quotient_of_order_two
    (a : ℕ) (ha : 4 ≤ a) (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ (a + 1))
    (hr : Group.rank G = 4) :
    ∃ H : FiniteGrp.{0}, Nat.card H = 2 ^ a ∧ Group.rank H = 4 ∧
      HasCentralElementaryFrattiniQuotient 1 G H := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 G := IsPGroup.of_card hG
  have hΦ : 2 ∣ Nat.card (frattini G) := by
    obtain ⟨n, hn⟩ := (hp.to_subgroup (frattini G)).exists_card_eq
    cases n with
    | zero =>
      have h := (frattini G).card_mul_index
      rw [hn, pow_zero, one_mul, index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hG] at h
      have h' := Nat.pow_right_injective (by decide : 1 < 2) h
      omega
    | succ n =>
      rw [hn, pow_succ]
      exact dvd_mul_left 2 _
  obtain ⟨K, hK, hc, hKΦ⟩ := exists_central_prime_le_normal hp (frattini G) hΦ
  apply rank_four_quotient_of_central_elementary_subgroup 1 a G hG hr K hK hc _ hKΦ
  intro x hx
  exact congrArg Subtype.val (hK ▸ (pow_card_eq_one' (x := (⟨x, hx⟩ : K))))

private theorem rank_four_mixed_descent_quotient_cover
    (G : FiniteGrp.{0}) (hG : Nat.card G = 512) (h : HasRankFourMixedCentralDescent G) :
    (∃ H Q : FiniteGrp.{0}, Nat.card Q = 64 ∧ Group.rank Q = 4 ∧
      HasCentralElementaryFrattiniQuotient 2 G H ∧ HasCentralElementaryFrattiniQuotient 1 H Q) ∨
    (∃ H Q : FiniteGrp.{0}, Nat.card Q = 64 ∧ Group.rank Q = 4 ∧
      HasCentralElementaryFrattiniQuotient 1 G H ∧ HasCentralElementaryFrattiniQuotient 2 H Q) := by
  obtain ⟨hr, hv | ⟨H, hp, hv⟩⟩ := h
  · obtain ⟨K, hcard, hc, hsq, hΦ⟩ := hv
    obtain ⟨H, hH, hrH, hGH⟩ :=
      rank_four_quotient_of_central_elementary_subgroup 2 7 G hG hr K hcard hc hsq hΦ
    obtain ⟨Q, hQ, hrQ, hHQ⟩ := rank_four_frattini_quotient_of_order_two 6 (by decide) H hH hrH
    exact Or.inl ⟨H, Q, hQ, hrQ, hGH, hHQ⟩
  · obtain ⟨K, hcard, hc, hsq, hΦ⟩ := hv
    obtain ⟨p, hsur, hk, hpc, hps, hpΦ⟩ := hp
    have hH : Nat.card H = 2 ^ 8 := by
      have heq := Subgroup.card_ker_mul_card_range p
      rw [MonoidHom.range_eq_top.mpr hsur, Subgroup.card_top, hG, hk] at heq
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 1) heq
    have hrH : Group.rank H = 4 :=
      (Group.rank_congr (QuotientGroup.quotientKerEquivOfSurjective p hsur)).symm.trans
        ((rank_eq_rank_quotient_of_le_frattini p.ker hpΦ).symm.trans hr)
    obtain ⟨Q, hQ, hrQ, hHQ⟩ :=
      rank_four_quotient_of_central_elementary_subgroup 2 6 H hH hrH K hcard hc hsq hΦ
    exact Or.inr ⟨H, Q, hQ, hrQ, ⟨p, hsur, hk, hpc, hps, hpΦ⟩, hHQ⟩

private theorem central_elementary_frattini_quotient_congr {r : ℕ}
    {G H H' : FiniteGrp.{0}} (h : HasCentralElementaryFrattiniQuotient r G H)
    (e : H ≃* H') : HasCentralElementaryFrattiniQuotient r G H' := by
  obtain ⟨p, hp, hc, hcent, hsq, hΦ⟩ := h
  refine ⟨e.toMonoidHom.comp p, e.surjective.comp hp, ?_⟩
  rw [MonoidHom.ker_comp_of_injective _ _ e.injective]
  exact ⟨hc, hcent, hsq, hΦ⟩

/-- The marked order-64 quotient representatives bound the mixed-size
central-descent family at rank four. -/
theorem order512_rank_four_mixed_central_descent_le
    {I : Type*} [Fintype I] (Q : I → FiniteGrp.{0}) (hQ : ∀ i, Nat.card (Q i) = 64)
    (q : ∀ i, FreeGroup (Fin 4) →* Q i) (hq : ∀ i, Function.Surjective (q i))
    (hPhi : ∀ i, (q i).ker ≤ exponentTwoLayer ⊤)
    (μ : I → ℕ) (hμ₂ : ∀ i, 2 ≤ μ i)
    (hμ : ∀ i, Module.finrank (ZMod 2) (ExponentTwoLayerSpace (q i).ker) ≤ μ i)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 64 → Group.rank G = 4 →
      ∃ i, Nonempty (G ≃* Q i)) :
    gWith HasRankFourMixedCentralDescent 512 ≤ 2 * ∑ i, 2 ^ (3 * μ i + 6) := by
  let P (i : Fin 2 × I) (G : FiniteGrp.{0}) := if i.1 = 0 then
    ∃ H : FiniteGrp.{0}, HasCentralElementaryFrattiniQuotient 2 G H ∧
      HasCentralElementaryFrattiniQuotient 1 H (Q i.2)
    else ∃ H : FiniteGrp.{0}, HasCentralElementaryFrattiniQuotient 1 G H ∧
      HasCentralElementaryFrattiniQuotient 2 H (Q i.2)
  have h := Higman.gWith_le_sum_of_order_cover P (n := 512) (P := HasRankFourMixedCentralDescent) (by
    intro G hG h
    rcases rank_four_mixed_descent_quotient_cover G hG h with
      ⟨H, K, hK, hrK, hGH, hHK⟩ | ⟨H, K, hK, hrK, hGH, hHK⟩
    · obtain ⟨i, ⟨e⟩⟩ := hcover K hK hrK
      refine ⟨(0, i), ?_⟩
      simp only [P, ite_eq_left rfl]
      exact ⟨H, hGH, central_elementary_frattini_quotient_congr hHK e⟩
    · obtain ⟨i, ⟨e⟩⟩ := hcover K hK hrK
      refine ⟨(1, i), ?_⟩
      simp only [P, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      exact ⟨H, hGH, central_elementary_frattini_quotient_congr hHK e⟩)
  have hweight (i : Fin 2 × I) : gWith (P i) 512 ≤ 2 ^ (3 * μ i.2 + 6) := by
    rcases i with ⟨j, i⟩
    fin_cases j
    · exact rank_four_fixed_root_one_two_count (Q i) (hQ i) (q i) (hq i) (hPhi i) _ (hμ i)
    · exact rank_four_fixed_root_two_one_count (Q i) (hQ i) (q i) (hq i) (hPhi i) _ (hμ₂ i) (hμ i)
  exact h.trans ((sum_le_sum fun i _ => hweight i).trans_eq (by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, two_mul]))

end Erdos1160

/-- info: 'Erdos1160.order512_rank_four_mixed_central_descent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_four_mixed_central_descent_le

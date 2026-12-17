module

public import Erdos1160.CollectiveSocleBalance
public import Erdos1160.GeneratorRankSylowNormalizerRemainder
public import Erdos1160.BinaryHeavyMatrixCatalogue
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # A collective type allowance for products of simple socle factors -/

@[expose] public section

open Finset Equiv

namespace Erdos1160

/-- The rank bound controls both generator tuples and outer automorphisms. -/
def IsBoundedRankSocleFactor (a : ℕ → ℕ) (H : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup H ∧ ¬ IsMulCommutative H ∧ Group.rank H ≤ 3 ∧ Group.rank H ≤ a (Nat.card H) + 1

/-- The regular action and Sylow normalizer actions are both available at each factor order. -/
def boundedRankSocleCensus (a : ℕ → ℕ) (d : ℕ) : ℕ :=
  min (d.factorial ^ (a d + 1)) (rankSylowNormalizerSimpleCensus d)

theorem gWith_boundedRankSocleFactor_le (a : ℕ → ℕ) (d : ℕ) :
    gWith (IsBoundedRankSocleFactor a) d ≤ boundedRankSocleCensus a d := by
  apply le_min
  · refine le_trans ?_ (gWith_of_embeds_perm_rank_le d d (a d + 1))
    apply Higman.gWith_le_of_order_cover
    intro G hG h
    let e := (Finite.equivFin G).trans (finCongr hG)
    let f := MulAction.toPermHom G G
    exact ⟨⟨e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp MulAction.toPerm_injective⟩,
      by simpa only [← hG] using h.2.2.2⟩
  · have hs : gWith (IsBoundedRankSocleFactor a) d ≤
        gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d :=
      Higman.gWith_le_of_order_cover fun _ _ h => ⟨h.1, h.2.1⟩
    exact hs.trans (gWith_simple_le_rankSylowNormalizerSimpleCensus d)

/-- This allowance grows with the number of prime factors of the whole socle. -/
def collectiveSocleTypeAllowance {k : ℕ} (s : Fin k → ℕ) : ℕ :=
  2 * (∑ i, (s i).primeFactorsList.length) - 4 * k

/-- Taking a regular action for each component suffices on sufficiently long profiles. -/
theorem collectiveSocleCensus_le_of_regular_actions (a : ℕ → ℕ) {k : ℕ} (s : Fin k → ℕ)
    (hs : ∀ i, 0 < s i) (h : ∀ i, s i * (a (s i) + 1) ≤ collectiveSocleTypeAllowance s) :
    (∏ i, boundedRankSocleCensus a (s i)) ≤ (∏ i, s i) ^ collectiveSocleTypeAllowance s := by
  rw [← Finset.prod_pow univ (collectiveSocleTypeAllowance s) s]
  apply prod_le_prod
  intro i _
  calc
    _ ≤ (s i).factorial ^ (a (s i) + 1) := min_le_left _ _
    _ ≤ ((s i) ^ s i) ^ (a (s i) + 1) := Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
    _ = (s i) ^ (s i * (a (s i) + 1)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (hs i) (h i)

/-- The binary parts are compared after multiplication across the whole profile. -/
def CollectiveSocleBounds (a : ℕ → ℕ) {k : ℕ} (s : Fin k → ℕ) : Prop :=
  (∏ i, boundedRankSocleCensus a (s i)) ≤ (∏ i, s i) ^ collectiveSocleTypeAllowance s ∧
    (∏ i, ordProj[2] (s i)) * ((∏ i, (s i) ^ a (s i)) * ordProj[2] k.factorial) ≤
      (∏ i, oddPart (s i)) ^ 2

/-- A product socle meeting the type and binary bounds at its actual component orders. -/
def HasCollectiveSocleProfile (a : ℕ → ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ k : ℕ, ∃ s : Fin (k + 1) → ℕ, CollectiveSocleBounds a s ∧
    HasProductSocleProfile (IsBoundedRankSocleFactor a) s G

/-- The product socle in an isomorphic model meets the collective type and binary bounds. -/
def HasCollectiveRankSocle (a : ℕ → ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ G : FiniteGrp.{0}, Nonempty (E ≃* G) ∧ HasCollectiveSocleProfile a G

theorem hasCollectiveRankSocle_mulEquiv_iff (a : ℕ → ℕ) (E F : FiniteGrp.{0}) (e : E ≃* F) :
    HasCollectiveRankSocle a E ↔ HasCollectiveRankSocle a F := by
  exact ⟨fun ⟨G, ⟨u⟩, h⟩ => ⟨G, ⟨e.symm.trans u⟩, h⟩,
    fun ⟨G, ⟨u⟩, h⟩ => ⟨G, ⟨e.trans u⟩, h⟩⟩

theorem binaryPartAtMostOddSquare_of_collectiveRankSocle {a : ℕ → ℕ}
    {E : FiniteGrp.{0}} (h : HasCollectiveRankSocle a E) : BinaryPartAtMostOddSquare (Nat.card E) := by
  classical
  obtain ⟨G, ⟨u⟩, k, s, hb, F, hF, ht⟩ := h
  let S (i : Fin (k + 1)) : Type := F i
  let : ∀ i, IsSimpleGroup (S i) := fun i => (hF i).2.1
  have hsize (i : Fin (k + 1)) : Nat.card (S i) = s i := (hF i).1
  rw [Nat.card_congr u.toEquiv]
  refine binaryPartAtMostOddSquare_of_collective_socle_ranks S (fun i => (hF i).2.2.1)
    (fun i => a (s i)) (fun i => (hF i).1 ▸ (hF i).2.2.2.2) ?_ G ht
  simpa only [hsize] using hb.2

private theorem collectiveRankSocle_fixed_profile {a : ℕ → ℕ} {n k : ℕ}
    (s : Fin k → ℕ) (hn : 0 < n) (hs : ∀ i, 0 < s i) (hd : (∏ i, s i) ∣ n)
    (hf : ∀ i, 2 ≤ (s i).primeFactorsList.length) (hb : CollectiveSocleBounds a s) :
    gWith (HasProductSocleProfile (IsBoundedRankSocleFactor a) s) n ≤
      n ^ (2 * n.primeFactorsList.length - 2 * k) := by
  let A := IsBoundedRankSocleFactor a
  have hOuter (H : FiniteGrp.{0}) (h : A H) :
      Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H ^ 2 := by
    let : IsSimpleGroup H := h.1
    exact card_outer_le_sq_of_center_eq_bot_of_rank_le_three
      ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center H)).resolve_right
        fun he => h.2.1 (Subgroup.center_eq_top_iff.mp he)) h.2.2.1
  have hSize (H : FiniteGrp.{0}) (h : A H) : 4 ≤ Nat.card H :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (two_le_primeFactorsList_length_of_nonabelian H h.2.1)).trans
      (two_pow_primeFactorsList_length_le Nat.card_pos.ne')
  have htypes : (∏ i, gWith A (s i)) ≤ n ^ collectiveSocleTypeAllowance s :=
    ((prod_le_prod fun i _ => gWith_boundedRankSocleFactor_le a (s i)).trans hb.1).trans
      (Nat.pow_le_pow_left (Nat.le_of_dvd hn hd) _)
  have hw := primeFactorsList_length_eq_sum_add_quotient_of_prod_dvd hn s hs hd
  have hk : 2 * k ≤ ∑ i, (s i).primeFactorsList.length := by
    calc
      2 * k = k * 2 := Nat.mul_comm _ _
      _ = ∑ _ : Fin k, (2 : ℕ) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := sum_le_sum fun i _ => hf i
  calc
    _ ≤ _ := gWith_product_socle_profile_le A (fun _ h => h.1) (fun _ h => h.2.1)
      hOuter hSize s hn hd
    _ ≤ n ^ collectiveSocleTypeAllowance s * n ^ (2 * (n / ∏ i, s i).primeFactorsList.length + 2 * k) :=
      Nat.mul_le_mul_right _ htypes
    _ = _ := by
      rw [← pow_add]
      exact congrArg (n ^ ·) (by unfold collectiveSocleTypeAllowance; omega)

/-- Count the orders of the factors once for each positive profile length. -/
private theorem gWith_collectiveSocleProfile_le (a : ℕ → ℕ) {n : ℕ} (hn1 : 1 < n) :
    gWith (HasCollectiveSocleProfile a) n ≤ n ^ (2 * n.primeFactorsList.length) := by
  classical
  have hn : 0 < n := by omega
  let A := IsBoundedRankSocleFactor a
  let w := n.primeFactorsList.length
  have hwpos : 0 < w := List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil n).mpr hn1)
  let I := Σ j : Fin w, Fin (j.val + 1) → Fin n
  let size (i : I) (j : Fin (i.1.val + 1)) : ℕ := (i.2 j).val + 1
  let valid (i : I) : Prop :=
    (∏ j, size i j) ∣ n ∧ (∀ j, 2 ≤ (size i j).primeFactorsList.length) ∧ CollectiveSocleBounds a (size i)
  let R (i : I) (G : FiniteGrp.{0}) := valid i ∧ HasProductSocleProfile A (size i) G
  have hsum : gWith (HasCollectiveSocleProfile a) n ≤ ∑ i : I, gWith (R i) n := by
    apply Higman.gWith_le_sum_of_order_cover R
    intro G hG hP
    obtain ⟨l, s, hb, hprofile⟩ := hP
    let k := l + 1
    have hk : 0 < k := Nat.succ_pos _
    obtain ⟨F, hF, hrad, ⟨e⟩⟩ := hprofile
    have hcard : Nat.card (socle G) = ∏ i, s i := by
      rw [Nat.card_congr e.toEquiv, Nat.card_pi]
      exact prod_congr rfl fun i _ => (hF i).1
    have hd : (∏ i, s i) ∣ n := hG ▸ hcard ▸ (socle G).card_subgroup_dvd_card
    have hs (i : Fin k) : 0 < s i ∧ s i ≤ n :=
      ⟨(hF i).1 ▸ Nat.card_pos, Nat.le_of_dvd hn ((dvd_prod_of_mem s (mem_univ i)).trans hd)⟩
    have hfactor (i : Fin k) : 2 ≤ (s i).primeFactorsList.length := by
      rw [← (hF i).1]
      exact two_le_primeFactorsList_length_of_nonabelian (F i) (hF i).2.2.1
    have hlength : (∑ i, (s i).primeFactorsList.length) ≤ w := by
      have he := primeFactorsList_length_eq_sum_add_quotient_of_prod_dvd hn s (fun i => (hs i).1) hd
      rw [show w = n.primeFactorsList.length from rfl, he]
      exact Nat.le_add_right _ _
    have hcount : k ≤ ∑ i, (s i).primeFactorsList.length := by
      calc
        k = ∑ _ : Fin k, (1 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun i _ => (by decide : 1 ≤ 2).trans (hfactor i)
    have hkw : k ≤ w := hcount.trans hlength
    let j : Fin w := ⟨l, by dsimp [k] at hkw; omega⟩
    let t (a : Fin (j.val + 1)) : Fin n := ⟨s a - 1, by
      have h := hs a
      omega⟩
    let i : I := ⟨j, t⟩
    have hi : size i = s := by
      funext a
      change s a - 1 + 1 = s a
      have h := (hs a).1
      omega
    refine ⟨i, ?_⟩
    change ((∏ a, size i a) ∣ n ∧ (∀ a, 2 ≤ (size i a).primeFactorsList.length) ∧ CollectiveSocleBounds a (size i)) ∧
      HasProductSocleProfile A (size i) G
    rw [hi]
    exact ⟨⟨hd, hfactor, hb⟩, F, hF, hrad, ⟨e⟩⟩
  have hterm (i : I) : gWith (R i) n ≤ n ^ (2 * w - 2 * (i.1.val + 1)) := by
    by_cases hi : valid i
    · have hpos (j : Fin (i.1.val + 1)) : 0 < size i j := Nat.succ_pos _
      have hprofile : gWith (R i) n ≤ gWith (HasProductSocleProfile A (size i)) n :=
        Higman.gWith_le_of_order_cover (fun _ _ h => h.2)
      exact hprofile.trans (collectiveRankSocle_fixed_profile (size i) hn hpos hi.1 hi.2.1 hi.2.2)
    · have hzero : gWith (R i) n = 0 := by
        change (classesWith (R i) n).ncard = 0
        rw [Set.ncard_eq_zero (classesWith_finite _ _)]
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨G, ⟨_, h⟩, _⟩
        exact hi h.1
      simpa only [hzero] using Nat.zero_le (n ^ (2 * w - 2 * (i.1.val + 1)))
  have hrow (j : Fin w) :
      (∑ s : Fin (j.val + 1) → Fin n, gWith (R ⟨j, s⟩) n) ≤ n ^ (2 * w - 1) := by
    let k := j.val + 1
    have hk : k ≤ w := Nat.succ_le_of_lt j.isLt
    have hkpos : 0 < k := Nat.succ_pos _
    calc
      _ ≤ ∑ _ : (Fin (j.val + 1) → Fin n), n ^ (2 * w - 2 * k) :=
        sum_le_sum fun s _ => hterm ⟨j, s⟩
      _ = n ^ k * n ^ (2 * w - 2 * k) := by
        simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_id, k]
      _ = n ^ (k + (2 * w - 2 * k)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hn (by omega)
  have hw : w ≤ n :=
    Nat.lt_two_pow_self.le.trans (two_pow_primeFactorsList_length_le hn.ne')
  calc
    _ ≤ ∑ i : I, gWith (R i) n := hsum
    _ = ∑ j : Fin w, ∑ s : Fin (j.val + 1) → Fin n, gWith (R ⟨j, s⟩) n := by
      change ∑ i : Sigma _, gWith (R i) n = _
      rw [← univ_sigma_univ, sum_sigma]
    _ ≤ ∑ _ : Fin w, n ^ (2 * w - 1) := sum_le_sum fun j _ => hrow j
    _ = w * n ^ (2 * w - 1) := by simp
    _ ≤ n * n ^ (2 * w - 1) := Nat.mul_le_mul_right _ hw
    _ = n ^ (2 * w) := by
      rw [← pow_succ', show 2 * w - 1 + 1 = 2 * w by omega]

/-- A prime divisor certifies both generator inequalities directly from the order. -/
theorem isBoundedRankSocleFactor_of_prime {a : ℕ → ℕ} {H : FiniteGrp.{0}} [IsSimpleGroup H]
    (hN : ¬ IsMulCommutative H) {p : ℕ} (hp : p.Prime) (hdiv : p ∣ Nat.card H)
    (h : Nat.card H < p ^ (min 3 (a (Nat.card H) + 1) + 1)) : IsBoundedRankSocleFactor a H := by
  have hr := simple_rank_le_of_prime_pow_gt hp hdiv h
  exact ⟨inferInstance, hN, hr.trans (min_le_left _ _), hr.trans (min_le_right _ _)⟩

theorem hasCollectiveRankSocle_of_profile {a : ℕ → ℕ} {E : FiniteGrp.{0}} {k : ℕ}
    {s : Fin (k + 1) → ℕ} (hb : CollectiveSocleBounds a s)
    (hs : HasProductSocleProfile (IsBoundedRankSocleFactor a) s E) : HasCollectiveRankSocle a E :=
  ⟨E, ⟨MulEquiv.refl _⟩, k, s, hb, hs⟩

/-- The terminal estimate includes all possible component types meeting the profile conditions. -/
theorem gWith_collectiveRankSocle_le_envelope (a : ℕ → ℕ) (d : ℕ) (hd : 0 < d) :
    gWith (fun E => solvableRadical E = ⊥ ∧ HasCollectiveRankSocle a E) d ≤ chiefFactorEnvelope d := by
  by_cases h1 : d = 1
  · subst d
    have h : gWith (fun E => solvableRadical E = ⊥ ∧ HasCollectiveRankSocle a E) 1 ≤ g 1 :=
      Set.ncard_le_ncard (Set.image_mono fun _ hg => hg.1) (classes_finite 1)
    rw [g_one] at h
    exact h.trans (chiefFactorEnvelope_pos (by decide : 0 < 1))
  have hsub : classesWith (fun E => solvableRadical E = ⊥ ∧ HasCollectiveRankSocle a E) d ⊆
      classesWith (HasCollectiveSocleProfile a) d := by
    rintro _ ⟨E, ⟨hE, _, G, ⟨u⟩, h⟩, rfl⟩
    exact ⟨G, ⟨(Nat.card_congr u.toEquiv).symm.trans hE, h⟩, ((cls_eq_iff E G).mpr ⟨u⟩).symm⟩
  have hw : 0 < chiefFactorWeight d := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ((Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans
    (gWith_collectiveSocleProfile_le a (by omega))).trans ?_
  unfold chiefFactorEnvelope
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d ^ (2 * d.primeFactorsList.length)) hw

/-- Arbitrary solvable radicals and outer extensions are included on the high binary-heavy rows. -/
theorem mul_sum_high_binary_heavy_collective_rank_socle_le (a : ℕ → ℕ) {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSolvableRadicalQuotientIn (HasCollectiveRankSocle a)) n) ≤ g (2 ^ m) := by
  classical
  let P := HasCollectiveRankSocle a
  have hrow (n : ℕ) : gWith (HasSolvableRadicalQuotientIn P) n ≤
      gWith (HasSmallCoreWithRadicalQuotientIn P n) n :=
    Higman.gWith_le_of_order_cover (P := HasSolvableRadicalQuotientIn P)
      (Q := HasSmallCoreWithRadicalQuotientIn P n) fun E hE h => by
        let D := FiniteGrp.of (E ⧸ solvableRadical E)
        have hD : HasCollectiveRankSocle a D := h
        have hb := binaryPartAtMostOddSquare_of_collectiveRankSocle (a := a) (E := D) hD
        exact hasSmallCoreWithRadicalQuotientIn_of_balanced (P := P) (E := E) (n := n) hE h hb
  let s := (Ico 1 (2 ^ m)).filter fun n => 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2
  have hsum := sum_le_sum (s := s) fun n _ => hrow n
  exact (Nat.mul_le_mul_left L hsum).trans
    (mul_sum_binary_heavy_small_core_radical_quotient_in_le P (hasCollectiveRankSocle_mulEquiv_iff a)
      (gWith_collectiveRankSocle_le_envelope a) hpower hM hbudget)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_high_binary_heavy_collective_rank_socle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_high_binary_heavy_collective_rank_socle_le

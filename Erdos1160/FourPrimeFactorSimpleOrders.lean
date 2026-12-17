module

public import Erdos1160.SimpleOrderSixty
public import Erdos1160.SmallSylowTransferSolvability
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.HigmanThirdLayerRankOneUnion
import OddOrder.FeitThompson

/-! # Nonsolvable orders with four prime factors counted with multiplicity -/

@[expose] public section

namespace Erdos1160

private theorem one_or_prime_of_factor_length_le_one {k : ℕ} (hk : 0 < k) (h : k.primeFactorsList.length ≤ 1) :
    k = 1 ∨ k.Prime := by
  have he := Nat.prod_primeFactorsList hk.ne'
  cases hL : k.primeFactorsList with
  | nil => exact Or.inl (by simpa only [hL, List.prod_nil] using he.symm)
  | cons p L =>
    have hlen : L.length = 0 := by rw [hL, List.length_cons] at h; omega
    obtain rfl := List.length_eq_zero_iff.mp hlen
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
    have hpk : p = k := by simpa [hL] using he
    exact Or.inr (hpk ▸ hp)

private theorem factor_length_binary_mul {a m : ℕ} (hm : 0 < m) :
    (2 ^ a * m).primeFactorsList.length = a + m.primeFactorsList.length := by
  have he := (Nat.perm_primeFactorsList_mul (Nat.two_pow_pos a).ne' hm.ne').length_eq
  simpa only [List.length_append, Nat.prime_two.primeFactorsList_pow, List.length_replicate] using he

private theorem solvable_order_twice_odd {m : ℕ} (hm : Odd m) (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ 1 * m) : Group.IsSolvable G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isSolvable_of_small_sylow_transfer (p := 2) (e := 1) (Or.inl rfl) hm.pos hm.not_two_dvd_nat
    (fun _ _ _ _ => by simp [smallSylowAutMultiple])
    (fun H hH => OddOrder.feitThompson (G := H) (hH.symm ▸ hm)) G hG

/-- When exactly four divides the order and three is absent, transfer gives a normal odd complement. -/
theorem solvable_order_four_times_odd_of_not_three_dvd {m : ℕ} (hm : Odd m) (h3 : ¬ 3 ∣ m)
    (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ 2 * m) : Group.IsSolvable G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : m.Coprime 6 := (Nat.coprime_two_right.mpr hm).mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  apply isSolvable_of_small_sylow_transfer (p := 2) (e := 2) (Or.inr rfl) hm.pos hm.not_two_dvd_nat _
    (fun H hH => OddOrder.feitThompson (G := H) (hH.symm ▸ hm)) G hG
  intro d hd _ _
  exact Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)) hc

/-- Every nonsolvable order is divisible by eight or twelve. -/
theorem eight_or_twelve_dvd_card_of_nonsolvable (G : FiniteGrp.{0}) (hn : ¬ Group.IsSolvable G) :
    8 ∣ Nat.card G ∨ 12 ∣ Nat.card G := by
  let a := (Nat.card G).factorization 2
  let m := oddPart (Nat.card G)
  have hm : Odd m := odd_oddPart Nat.card_pos.ne'
  have hcard : Nat.card G = 2 ^ a * m := (two_pow_mul_oddPart _).symm
  by_cases h : 3 ≤ a
  · exact Or.inl (hcard.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h) m)
  interval_cases a
  · rw [pow_zero, one_mul] at hcard
    exact (hn (OddOrder.feitThompson (G := G) (hcard.symm ▸ hm))).elim
  · exact (hn (solvable_order_twice_odd hm G hcard)).elim
  · have h3 : 3 ∣ m := by by_contra h3; exact hn (solvable_order_four_times_odd_of_not_three_dvd hm h3 G hcard)
    obtain ⟨q, hq⟩ := h3
    exact Or.inr ⟨q, by rw [hcard, hq]; ring⟩

private theorem solvable_order_twelve_times_prime {q : ℕ} (hp : q.Prime) (hq : 7 ≤ q)
    (G : FiniteGrp.{0}) (hG : Nat.card G = 12 * q) : Group.IsSolvable G := by
  let : Fact q.Prime := ⟨hp⟩
  have hn : ¬ q ∣ 12 := by
    intro h
    rcases hp.dvd_mul.mp (show q ∣ 3 * 4 from h) with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
    · have := Nat.le_of_dvd (by decide : 0 < 4) h; omega
  apply isSolvable_of_small_sylow_transfer (p := q) (e := 1) (m := 12)
    (Or.inl rfl) (by decide) hn _ _ G (by simpa only [pow_one, mul_comm q 12] using hG)
  · intro d hd hmod hn1
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hle := Nat.le_of_dvd (by decide : 0 < 12) hdvd
    have hbig : 6 < d := by
      by_contra! hh
      have hf : d % q = 1 % q := hmod
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hf
      exact hn1 hf
    have hcases : ∀ i : Fin 13, i.val ∣ 12 → 6 < i.val → i.val = 12 := by decide +kernel
    have he : d = 12 := hcases ⟨d, by omega⟩ hdvd hbig
    rw [he]
    simp
  · intro H hH
    exact isSolvable_of_primeFactors_card_le_two H (by rw [hH]; decide +kernel)

/-- Transfer at the prime two forces the factor three, then transfer at the remaining
prime forces it to be five. This conclusion is uniform over all finite groups. -/
theorem card_eq_sixty_of_nonsolvable_of_factor_length_le_four (G : FiniteGrp.{0})
    (hn : ¬ Group.IsSolvable G) (hΩ : (Nat.card G).primeFactorsList.length ≤ 4) : Nat.card G = 60 := by
  let a := (Nat.card G).factorization 2
  let m := oddPart (Nat.card G)
  have hm : Odd m := odd_oddPart Nat.card_pos.ne'
  have hcard : Nat.card G = 2 ^ a * m := (two_pow_mul_oddPart _).symm
  have hlen : a + m.primeFactorsList.length ≤ 4 := (factor_length_binary_mul hm.pos).symm.le.trans (hcard ▸ hΩ)
  have hodd (H : FiniteGrp.{0}) (hH : Nat.card H = m) : Group.IsSolvable H :=
    OddOrder.feitThompson (G := H) (hH.symm ▸ hm)
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, pow_zero, one_mul] at hcard
    exact hn (hodd G hcard)
  have ha1 : a ≠ 1 := fun ha => hn (solvable_order_twice_odd hm G (ha ▸ hcard))
  have ha2 : a = 2 := by
    by_contra h
    have hshort : m.primeFactorsList.length ≤ 1 := by omega
    have hbound : m.primeFactors.card ≤ 1 := by
      rcases one_or_prime_of_factor_length_le_one hm.pos hshort with hm1 | hmp
      · rw [hm1]; simp
      · simp [hmp.primeFactors]
    apply hn
    apply isSolvable_of_primeFactors_card_le_two
    rw [hcard, Nat.primeFactors_mul (Nat.two_pow_pos _).ne' hm.pos.ne', Nat.primeFactors_pow 2 ha0]
    exact (Finset.card_union_le _ _).trans (by rw [Nat.prime_two.primeFactors, Finset.card_singleton]; omega)
  have h3 : 3 ∣ m := by
    by_contra h3
    exact hn (solvable_order_four_times_odd_of_not_three_dvd hm h3 G (ha2 ▸ hcard))
  obtain ⟨q, hq⟩ := h3
  have hq0 : 0 < q := by have := hm.pos; omega
  have hG : Nat.card G = 12 * q := by rw [hcard, ha2, hq]; ring
  have hlen3 := (Nat.perm_primeFactorsList_mul (by decide : 3 ≠ 0) hq0.ne').length_eq
  simp only [List.length_append, Nat.primeFactorsList_prime Nat.prime_three, List.length_singleton] at hlen3
  rw [hq] at hlen
  have hqshort : q.primeFactorsList.length ≤ 1 := by omega
  have h60 : 5 ≤ q := by
    by_contra! ht
    interval_cases q <;> exact (hn (isSolvable_of_primeFactors_card_le_two G
      (hG.symm ▸ (by decide +kernel)))).elim
  have hqprime : q.Prime := (one_or_prime_of_factor_length_le_one hq0 hqshort).resolve_left (by omega)
  by_cases h5 : q = 5
  · simpa only [h5] using hG
  have h6 : q ≠ 6 := by intro h; exact (by decide : ¬ Nat.Prime 6) (h ▸ hqprime)
  exact (hn (solvable_order_twelve_times_prime hqprime (by omega) G hG)).elim

/-- The alternating group of degree five is the only nonsolvable group in this range. -/
theorem alternating_five_of_nonsolvable_of_factor_length_le_four (G : FiniteGrp.{0})
    (hn : ¬ Group.IsSolvable G) (hΩ : (Nat.card G).primeFactorsList.length ≤ 4) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have hG := card_eq_sixty_of_nonsolvable_of_factor_length_le_four G hn hΩ
  have hsmaller (H : FiniteGrp.{0}) (hd : Nat.card H ∣ Nat.card G) (hne : Nat.card H ≠ Nat.card G) :
      Group.IsSolvable H := by
    by_contra hH
    have hw := (Nat.primeFactorsList_sublist_of_dvd hd Nat.card_pos.ne').length_le.trans hΩ
    exact hne ((card_eq_sixty_of_nonsolvable_of_factor_length_le_four H hH hw).trans hG.symm)
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let : IsSimpleGroup G := by
    refine ⟨?_⟩
    intro N _
    by_cases hb : N = ⊥
    · exact Or.inl hb
    by_cases ht : N = ⊤
    · exact Or.inr ht
    let : Group.IsSolvable N := hsmaller (FiniteGrp.of N) N.card_subgroup_dvd_card (fun he => ht (N.eq_top_of_card_eq he))
    let : Group.IsSolvable (G ⧸ N) := hsmaller (FiniteGrp.of (G ⧸ N)) N.card_quotient_dvd_card (by
      intro he
      have hmul := N.card_eq_card_quotient_mul_card_subgroup
      change Nat.card (G ⧸ N) = Nat.card G at he
      rw [he] at hmul
      apply hb
      apply N.eq_bot_of_card_eq
      apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := G))
      rw [← hmul, mul_one])
    exact (hn (Group.isSolvable_of_subgroup_quotient N)).elim
  exact mulEquiv_alternating_five_of_simple_sixty hG

theorem gWith_nonsolvable_le_one_of_factor_length_le_four {d : ℕ} (hΩ : d.primeFactorsList.length ≤ 4) :
    gWith (fun G => ¬ Group.IsSolvable G) d ≤ 1 := by
  apply (Set.ncard_le_one_iff (classesWith_finite _ d)).mpr
  rintro _ _ ⟨G, ⟨hG, hn⟩, rfl⟩ ⟨H, ⟨hH, hn'⟩, rfl⟩
  obtain ⟨u⟩ := alternating_five_of_nonsolvable_of_factor_length_le_four G hn (hG.symm ▸ hΩ)
  obtain ⟨v⟩ := alternating_five_of_nonsolvable_of_factor_length_le_four H hn' (hH.symm ▸ hΩ)
  exact (cls_eq_iff G H).mpr ⟨u.trans v.symm⟩

/-- At every order with at most four prime factors there is at most one nonabelian simple group. -/
theorem simple_type_census_of_factor_length_le_four {d : ℕ} (hΩ : d.primeFactorsList.length ≤ 4) :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) d ≤ 1 := by
  apply le_trans _ (gWith_nonsolvable_le_one_of_factor_length_le_four hΩ)
  apply Higman.gWith_le_of_order_cover
  rintro G _ ⟨hs, hnc⟩ hsolv
  let : IsSimpleGroup G := hs
  exact hnc ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hsolv⟩⟩

/-- Six type parameters now suffice beyond the completely classified four-factor orders. -/
theorem simple_type_census_of_sextic_bound
    (h : ∀ d, 5 ≤ d.primeFactorsList.length → gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) d ≤ d ^ 6) (d : ℕ) :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) d ≤ d ^ (2 * d.primeFactorsList.length - 4) := by
  by_cases hd : d = 0
  · subst d
    simpa using simple_type_census_of_factor_length_le_four (d := 0) (by simp)
  by_cases hw : d.primeFactorsList.length ≤ 4
  · exact (simple_type_census_of_factor_length_le_four hw).trans (Nat.one_le_pow _ _ (by omega))
  · exact (h d (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- The remaining factor census concerns only nonsolvable order shapes. -/
theorem simple_type_census_of_sextic_bound_on_nonsolvable_orders
    (h : ∀ d, 5 ≤ d.primeFactorsList.length → 3 ≤ d.primeFactors.card → (8 ∣ d ∨ 12 ∣ d) →
      gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) d ≤ d ^ 6) (d : ℕ) :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) d ≤ d ^ (2 * d.primeFactorsList.length - 4) := by
  apply simple_type_census_of_sextic_bound _ d
  intro s hs
  by_cases hex : ∃ G : FiniteGrp.{0}, Nat.card G = s ∧ IsSimpleGroup G ∧ ¬ IsMulCommutative G
  · obtain ⟨G, rfl, hsimple, hnc⟩ := hex
    let : IsSimpleGroup G := hsimple
    have hn : ¬ Group.IsSolvable G := fun hg => hnc ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hg⟩⟩
    have hthree := mt (isSolvable_of_primeFactors_card_le_two G) hn
    exact h _ hs (by omega) (eight_or_twelve_dvd_card_of_nonsolvable G hn)
  · have he : {G : FiniteGrp.{0} | Nat.card G = s ∧ IsSimpleGroup G ∧ ¬ IsMulCommutative G} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      exact fun G hG => hex ⟨G, hG⟩
    simp [gWith, he]

end Erdos1160

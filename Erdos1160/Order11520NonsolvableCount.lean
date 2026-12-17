module

public import Erdos1160.Order5760SimpleCount
public import Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.PrimeOrderGeneratorCensus
import Erdos1160.FifteenExtensionReduction

/-! # Nonsolvable groups of order 11520 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private noncomputable def order11520Aut (s : ℕ) : ℕ :=
  if s = 5760 then 384 ^ 5 else catalogueAut s

private noncomputable def order11520Cap (s : ℕ) : ℕ :=
  if s = 5760 then 5648944627190568517632000 else catalogueCap s

private noncomputable def order11520RadicalCap (S : Finset ℕ) (d : ℕ) : ℕ :=
  let c := ∑ s ∈ S.filter (· ∣ d), order11520Cap s * (order11520Aut s / s) ^ (d / s).primeFactorsList.length
  if d ∈ properTerminalOrders then min (properTerminalCap d) c else c

private theorem card_mulAut_order5760_le (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 5760)
    (hns : ¬ Group.IsSolvable G) : Nat.card (MulAut G) ≤ 384 ^ 5 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have h := actual_incidence_conditions 3 (by decide : 2 < 5760) hG
    (by decide : 5760 = 5 * 1152) (by decide) hns P
  have ht : ∀ r ∈ (1152 : ℕ).divisors, primeSylowIncidenceConditions 3 5760 5 r →
      r = 36 ∨ r = 96 ∨ r = 576 := by decide +kernel
  have h96 : Nat.card (Sylow 5 G) = 96 := by
    rcases ht _ h.2.2.1 h.2.2.2 with hn | hn | hn
    · exact (false_of_simple_order5760_thirty_six_fives hG hn).elim
    · exact hn
    · exact (false_of_simple_order5760_five_hundred_seventy_six_fives hG hn).elim
  have hd : 5 ∣ Nat.card G := hG ▸ (by decide : 5 ∣ 5760)
  obtain ⟨T, hT, ho, he⟩ := exists_generators_of_prime_order_test Nat.prime_five hd hG
    (by decide : 0 < 5) (by rw [← socleFactoredDivisors_eq]; decide +kernel)
  have hb := card_mulAut_le_prime_order_generator_choices T hT ho he
    (exists_prime_orderOf_dvd_card' (G := G) 5 hd)
  have hP (Q : Sylow 5 G) : Nat.card Q = 5 := (sylow_card_index_of_card_eq_prime_pow_mul Q
    (a := 1) (k := 1152) hG (by decide)).1
  have hh := card_prime_order_elements_le_sylow_mul hP
  rw [h96] at hh
  exact hb.trans (Nat.pow_le_pow_left hh _)

private theorem simple_odd_fifteen_card (G : FiniteGrp.{0}) [IsSimpleGroup G]
    {a : ℕ} (hg : Nat.card G = 2 ^ a * 15) (hn : ¬ Group.IsSolvable G) : Nat.card G = 60 ∨ Nat.card G = 120 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  have hc : P.normalCore = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right (fun h => by
    have ht := top_le_iff.mp (h ▸ P.normalCore_le)
    have hi := (sylow_card_index_of_card_eq_prime_pow_mul P hg (by decide)).2
    rw [ht,Subgroup.index_top] at hi
    contradiction)
  have hh := P.normalCore.card_mul_index
  rw [P.normalCore.index_eq_card, hc, Subgroup.card_bot, one_mul] at hh
  rcases nonsolvable_sylow_core_mulEquiv_alternating_or_symmetric_five P hg hn with h | h
  · obtain ⟨e⟩ := h
    have he := Nat.card_congr e.toEquiv
    rw [hc, nat_card_alternatingGroup, Nat.card_fin] at he
    exact Or.inl (hh.symm.trans he)
  · obtain ⟨e⟩ := h
    have he := Nat.card_congr e.toEquiv
    rw [hc, Nat.card_perm, Nat.card_fin] at he
    exact Or.inr (hh.symm.trans he)

private theorem simple_order11520_sylow_fives (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 11520)
    (hn : ¬ Group.IsSolvable G) : Nat.card (Sylow 5 G) = 96 ∨ Nat.card (Sylow 5 G) = 576 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 5 G := default
  have h := actual_incidence_conditions 3 (by decide : 2 < 11520) hg
    (by decide : 11520 = 5 * 2304) (by decide) hn P
  have ht : ∀ r ∈ (2304 : ℕ).divisors, primeSylowIncidenceConditions 3 11520 5 r →
      r = 36 ∨ r = 96 ∨ r = 576 := by decide +kernel
  refine (ht _ h.2.2.1 h.2.2.2).resolve_left ?_
  intro he
  let T : Sylow 2 (Subgroup.normalizer (P : Set G)) := default
  have hm : Nat.card (Subgroup.normalizer (P : Set G)) = 320 := by rw [h.2.1, he]
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 6) (k := 5) hm (by decide)).1
  apply false_of_thirty_six_sylow_fives_of_large_two_part (by rw [hg]; decide) _ he P T (by rw [hT]; decide)
    (by rw [hT,hg]; decide)
  intro Q
  exact (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 2304) hg (by decide)).1

theorem gWith_order11520_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 11520 ≤
      gWith (fun G => IsSimpleGroup G ∧ (Nat.card (Sylow 5 G) = 96 ∨ Nat.card (Sylow 5 G) = 576)) 11520 +
      20046327109082187190342786394148097 := by
  let n : ℕ := 11520
  let fuel : ℕ := 8
  let S : Finset ℕ := {60,360,720,5760}
  let D : Finset ℕ := {60,120,180,240,360,480,720,960,1440,1920,2880,3840,5760}
  have hn : 1 < n := by decide
  have hn0 : 0 < n := by omega
  have hsn : ∀ s ∈ S, s ∣ n ∧ s ≠ n := by decide +kernel
  have hpair : ∀ a ∈ insert n S, ∀ b ∈ insert n S, ¬ a * b ∣ n := by decide +kernel
  have hD : ∀ d ∈ socleFactoredDivisors n, d ≠ n → (∃ s ∈ S, s ∣ d) → d ∈ D := by decide +kernel
  have hdn : ∀ d ∈ D, d ∣ n ∧ 1 < d ∧ d ≠ n ∧ n ≤ 2^fuel*d := by decide +kernel
  have hc (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hns : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ n) : Nat.card H = n ∨ Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    have ht : ∀ m ∈ socleFactoredDivisors n, m = n ∨ m ∈ S ∨ m = 1920 ∨ m = 3840 ∨ extraExcluded m := by decide +kernel
    rcases ht _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn0.ne'⟩) with he | he | he | he | he
    · exact Or.inl he
    · exact Or.inr he
    · have hh := simple_odd_fifteen_card (a := 7) H he hns
      omega
    · have hh := simple_odd_fifteen_card (a := 8) H he hns
      omega
    · exact (extraExcluded_false H hns he).elim
  have hS : ∀ s ∈ S, s = 5760 ∨ s ∈ catalogueOrders := by decide +kernel
  have haut (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hna : ¬ IsMulCommutative H)
      (hs : Nat.card H ∈ S) : Nat.card (MulAut H) ≤ order11520Aut (Nat.card H) := by
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 5760
    · have hns : ¬ Group.IsSolvable H := fun h => hna (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h))
      simp only [order11520Aut, he]
      exact card_mulAut_order5760_le H he hns
    · simpa [order11520Aut, he] using catalogueAut_le H hi hna ((hS _ hs).resolve_left he)
  have hcap (s : ℕ) (hs : s ∈ S) :
      gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ order11520Cap s := by
    by_cases he : s = 5760
    · subst s
      exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans gWith_order5760_simple_le
    · simpa [order11520Cap, he] using catalogueCap_le ((hS _ hs).resolve_left he)
  have hself : gWith (fun G => solvableRadical G = ⊥) n ≤
      gWith (fun G => IsSimpleGroup G) n + (∑ s ∈ S.filter (· ∣ n), order11520Cap s * (order11520Aut s / s) ^ (n / s).primeFactorsList.length) := by
    have hh := radical_free_le_simple_add_proper_socle_cost hn S order11520Aut order11520Cap
      (fun h => (hsn _ h).2 rfl) hc hpair (fun H hi hna h => haut H hi hna h)
      (fun _ h => hcap _ h) (le_rfl (a := gWith (fun G => IsSimpleGroup G) n))
    simpa only [filter_true_of_mem (fun s h => (hsn s h).1)] using hh
  have hproper (d : ℕ) (hd : d ∈ D) : gWith (fun G => solvableRadical G = ⊥) d ≤ order11520RadicalCap S d := by
    obtain ⟨hdv,hgt,hne,_⟩ := hdn _ hd
    have hh := radical_free_le_single_simple_socle_cost hgt (S.filter (· ∣ d)) order11520Aut order11520Cap
      (fun H hi hns hdiv => mem_filter.mpr ⟨(hc H hi hns (hdiv.trans hdv)).resolve_left
        (fun he => hne (Nat.dvd_antisymm hdv (he ▸ hdiv))),hdiv⟩)
      (fun a ha b hb he => hpair a (mem_insert_of_mem (mem_filter.mp ha).1) b
        (mem_insert_of_mem (mem_filter.mp hb).1) (he.trans hdv))
      (fun H hi hna h => haut H hi hna (mem_filter.mp h).1)
      (fun _ h => hcap _ (mem_filter.mp h).1)
    unfold order11520RadicalCap
    split
    · exact le_min (properTerminalCap_sound ‹_›) hh
    · exact hh
  let B (d : ℕ) := if d = n then gWith (fun G => IsSimpleGroup G) n + (∑ s ∈ S.filter (· ∣ n), order11520Cap s * (order11520Aut s / s) ^ (n / s).primeFactorsList.length) else order11520RadicalCap S d
  have hcov (G : FiniteGrp.{0}) (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) :
      Nat.card (G ⧸ solvableRadical G) ∈ insert n D :=
    single_socle_terminal_of_aut_divisor (S := insert n S) (fun H hi hs h => mem_insert.mpr (hc H hi hs h))
      (fun H _ hm d hd hh _ => mem_insert.mpr (by
        by_cases he : d = n
        · exact Or.inl he
        · refine Or.inr (hD _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn0.ne'⟩) he ?_)
          exact ⟨_,(mem_insert.mp hm).resolve_left (fun h => he (Nat.dvd_antisymm hd (h ▸ hh))),hh⟩))
      hpair G hG hns
  have hl := nonsolvable_le_sum_of_radical_quotient_cost (fuel := fuel) hn0 (insert n D) B hcov
    (fun d hd => by rcases mem_insert.mp hd with rfl | h
                    · simpa [B] using hself
                    · simpa [B,(hdn _ h).2.2.1] using hproper _ h)
    (fun d hd => by rcases mem_insert.mp hd with rfl | h
                    · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
                    · exact (hdn _ h).2.2.2)
  rw [sum_insert (fun h => (hdn _ h).2.2.1 rfl)] at hl
  have he : refinedRadicalChiefLiftMultiplier n fuel n = 1 := by
    cases fuel <;> simp [refinedRadicalChiefLiftMultiplier, radicalChiefLiftMultiplier]
  simp only [B,ite_eq_left rfl,he,mul_one] at hl
  have hlower : gWith (fun G => IsSimpleGroup G) n ≤
      gWith (fun G => IsSimpleGroup G ∧ (Nat.card (Sylow 5 G) = 96 ∨ Nat.card (Sylow 5 G) = 576)) 11520 := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hs
    let : IsSimpleGroup G := hs
    refine ⟨hs,simple_order11520_sylow_fives G hG ?_⟩
    intro h
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
    have hp : Nat.Prime (Nat.card G) := IsSimpleGroup.prime_card
    change Nat.card G = 11520 at hG
    rw [hG] at hp
    have he' := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 11520)
    omega
  have hsumb : (∑ d ∈ D, B d * refinedRadicalChiefLiftMultiplier d fuel n) =
      ∑ d ∈ D, order11520RadicalCap S d * refinedRadicalChiefLiftMultiplier d fuel n := by
    apply sum_congr rfl
    intro d hd
    simp [B,(hdn _ hd).2.2.1]
  rw [hsumb] at hl
  rw [Nat.add_assoc] at hl
  exact hl.trans (Nat.add_le_add hlower (by decide +kernel))

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order11520_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order11520_nonsolvable_le

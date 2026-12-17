module

public import Erdos1160.Order6300ClassCount
import Erdos1160.TISylowOrbit

@[expose] public section

open Subgroup

namespace Erdos1160.SeedThirteen

theorem order6300_simple_cover (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6300) :
    Order6300SmallAction G ∨ HasRegularPrimeGeneratorModel 25 7 G := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  by_cases hs : ∃ P Q : Sylow 5 G, P ≠ Q ∧ P.toSubgroup ⊓ Q.toSubgroup ≠ ⊥
  · obtain ⟨P, Q, hpq, hi⟩ := hs
    exact Or.inl (order6300_small_action_of_shared_five G hG hpq hi)
  have hti (P Q : Sylow 5 G) (h : P ≠ Q) : P.toSubgroup ⊓ Q.toSubgroup = ⊥ :=
    of_not_not (fun hi => hs ⟨P, Q, h, hi⟩)
  let P : Sylow 5 G := default
  have hp : Nat.card P = 25 ∧ P.index = 252 := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) hG (by decide)
  have hm := card_sylow_modEq_one_of_trivial_intersections P (by
    intro R S x hx hr hs'
    by_contra h
    have hi : x ∈ R.toSubgroup ⊓ S.toSubgroup := ⟨hr, hs'⟩
    exact hx (mem_bot.mp (hti R S h ▸ hi)))
  rw [hp.1] at hm
  have hd : Nat.card (Sylow 5 G) ∣ 252 := hp.2 ▸ P.card_dvd_index
  have hh : ∀ d ∈ socleFactoredDivisors 252, d ≡ 1 [MOD 25] → d = 1 ∨ d = 126 := by decide +kernel
  rcases hh _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) hm with h | h
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : P.toSubgroup.Normal := P.normal_of_subsingleton
    have hcard := hp.1
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with he | he
    · rw [he, card_bot] at hcard
      contradiction
    · rw [he, card_top, hG] at hcard
      contradiction
  · have htis (R : Sylow 5 G) (hne : R ≠ P) := hti P R hne.symm
    obtain ⟨t, ht, hinv, hfus, hsmall⟩ := order6300_ti_involution G hG P h htis
    let Q : Sylow 7 G := default
    obtain ⟨h2N, hC | hcover⟩ := order6300_seven_normalizer_cases G hG Q t hfus hsmall
    · exact (false_of_order6300_small_centralizers G hG P default Q t ht hinv hfus hsmall h htis h2N hC).elim
    · exact hcover

theorem gWith_order6300_simple_le :
    gWith (fun G => IsSimpleGroup G) 6300 ≤ 748650358271961417600 := by
  have hc : classesWith (fun G => IsSimpleGroup G) 6300 ⊆
      classesWith Order6300SmallAction 6300 ∪ classesWith (HasRegularPrimeGeneratorModel 25 7) 6300 := by
    rintro _ ⟨G, ⟨hG, hsimple⟩, rfl⟩
    let : IsSimpleGroup G := hsimple
    rcases order6300_simple_cover G hG with ha | hb
    · exact Or.inl ⟨G, ⟨hG, ha⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hb⟩, rfl⟩
  exact ((Set.ncard_le_ncard hc ((classesWith_finite _ _).union (classesWith_finite _ _))).trans
    (Set.ncard_union_le _ _)).trans (Nat.add_le_add gWith_order6300_small_action_le gWith_order6300_regular_five_le)

end Erdos1160.SeedThirteen

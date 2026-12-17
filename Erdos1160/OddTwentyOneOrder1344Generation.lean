module

public import Erdos1160.OddTwentyOneSylowSevenRemainder
public import Erdos1160.OddTwentyOneRelativeCount

/-!
# Generation over the Sylow seven normalizer at order 1344
-/

@[expose] public section

namespace Erdos1160

local instance oddTwentyOneOrder1344GenerationPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddTwentyOneOrder1344GenerationPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

variable {Q : Type*} [Group Q] [Finite Q]

/-- The Sylow seven normalizer is a Hall subgroup in the order-1344 case. -/
theorem card_normalizer_seven_of_card_1344
    (hQ : Nat.card Q = 1344) (h64 : Nat.card (Sylow 7 Q) = 64) (P : Sylow 7 Q) :
    Nat.card (Subgroup.normalizer (P : Set Q)) = 21 := by
  have h := (Subgroup.normalizer (P : Set Q)).card_mul_index
  rw [← P.card_eq_index_normalizer, h64, hQ] at h
  omega

/-- Subgroups above the Hall normalizer have order 21, 168, or 1344. -/
theorem card_overgroup_normalizer_seven_of_card_1344
    (hQ : Nat.card Q = 1344) (h64 : Nat.card (Sylow 7 Q) = 64) (P : Sylow 7 Q)
    (K : Subgroup Q) (hHK : Subgroup.normalizer (P : Set Q) ≤ K) :
    Nat.card K = 21 ∨ Nat.card K = 168 ∨ Nat.card K = 1344 := by
  let H := Subgroup.normalizer (P : Set Q)
  have hH : Nat.card H = 21 := card_normalizer_seven_of_card_1344 hQ h64 P
  have hN : Nat.card (H.subgroupOf K) = 21 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv).trans hH
  have hHdiv : 21 ∣ Nat.card K := hN ▸ (H.subgroupOf K).card_subgroup_dvd_card
  have hQ' : Nat.card Q = 2 ^ 6 * 21 := hQ
  have hKdiv : Nat.card K ∣ 2 ^ 6 * 21 := hQ' ▸ K.card_subgroup_dvd_card
  obtain ⟨b, c, hb, hc, hK⟩ := exists_dvd_and_dvd_of_dvd_mul hKdiv
  obtain ⟨u, hu, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  have hcop : Nat.Coprime 21 (2 ^ u) := (by decide : Nat.Coprime 21 2).pow_right u
  have h21 : 21 ∣ c := hcop.dvd_of_dvd_mul_left (hK ▸ hHdiv)
  have hK' : Nat.card K = 2 ^ u * 21 := hK.trans (congrArg (2 ^ u * ·) (Nat.dvd_antisymm hc h21))
  have hPK : (P : Subgroup Q) ≤ K := Subgroup.le_normalizer.trans hHK
  let R := P.subtype hPK
  have hnorm : Nat.card (Subgroup.normalizer (R : Set K)) = 21 := by
    change Nat.card (Subgroup.normalizer (((P : Subgroup Q).subgroupOf K) : Set K)) = 21
    rw [← Subgroup.subgroupOf_normalizer_eq hPK]
    exact hN
  obtain ⟨j, hj, hcard⟩ := exists_sylow_seven_count_pow_eight_of_odd_twenty_one hK'
  have hKcount := (Subgroup.normalizer (R : Set K)).card_mul_index
  rw [hnorm, ← R.card_eq_index_normalizer, hcard] at hKcount
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact Or.inl hKcount.symm
  · exact Or.inr (Or.inl hKcount.symm)
  · exact Or.inr (Or.inr hKcount.symm)

/-- Two elements of one Sylow two subgroup, together with the Sylow seven
normalizer, generate the entire order-1344 group. -/
theorem exists_two_binary_generators_over_normalizer_of_card_1344
    (hQ : Nat.card Q = 1344) (h64 : Nat.card (Sylow 7 Q) = 64)
    (P : Sylow 7 Q) (S : Sylow 2 Q) :
    ∃ q : Fin 2 → Q, (∀ i, q i ∈ S.toSubgroup) ∧
      Subgroup.closure ((Subgroup.normalizer (P : Set Q) : Set Q) ∪ Set.range q) = ⊤ := by
  classical
  let H := Subgroup.normalizer (P : Set Q)
  have hH : Nat.card H = 21 := card_normalizer_seven_of_card_1344 hQ h64 P
  have hS : Nat.card S = 64 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 6) (k := 21) hQ (by decide)).1
  have exists_outside (K : Subgroup Q) (hK : H ≤ K) (hne : K ≠ ⊤) :
      ∃ t : Q, t ∈ S.toSubgroup ∧ t ∉ K := by
    by_contra! h
    have hSk : S.toSubgroup ≤ K := h
    have hdS : 64 ∣ Nat.card K := by
      have hd := (S.toSubgroup.subgroupOf K).card_subgroup_dvd_card
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSk).toEquiv, hS] at hd
    have hdH : 21 ∣ Nat.card K := by
      have hd := (H.subgroupOf K).card_subgroup_dvd_card
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK).toEquiv, hH] at hd
    have hd : 1344 ∣ Nat.card K := (by decide : Nat.Coprime 64 21).mul_dvd_of_dvd_of_dvd hdS hdH
    have hk : Nat.card K = 1344 := Nat.dvd_antisymm (hQ ▸ K.card_subgroup_dvd_card) hd
    exact hne (K.eq_top_of_card_eq (hk.trans hQ.symm))
  have hHne : H ≠ ⊤ := fun he => by
    rw [he, Subgroup.card_top, hQ] at hH
    contradiction
  obtain ⟨t, htS, htH⟩ := exists_outside H le_rfl hHne
  let K := Subgroup.closure ((H : Set Q) ∪ {t})
  have hHK : H ≤ K := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  have htK : t ∈ K := Subgroup.subset_closure (Or.inr rfl)
  have hK21 : Nat.card K ≠ 21 := fun hc =>
    htH ((Subgroup.eq_of_le_of_card_ge hHK (hH.trans hc.symm).ge).symm ▸ htK)
  have hpair : ∃ s ∈ S.toSubgroup,
      Subgroup.closure ((H : Set Q) ∪ ({t} ∪ {s})) = ⊤ := by
    by_cases hKtop : K = ⊤
    · refine ⟨1, S.toSubgroup.one_mem, top_unique ?_⟩
      rw [← hKtop]
      exact Subgroup.closure_mono fun x hx => hx.imp_right Or.inl
    · obtain ⟨s, hsS, hsK⟩ := exists_outside K hHK hKtop
      let L := Subgroup.closure ((H : Set Q) ∪ ({t} ∪ {s}))
      have hKL : K ≤ L := Subgroup.closure_mono fun x hx => hx.imp_right Or.inl
      have hsL : s ∈ L := Subgroup.subset_closure (Or.inr (Or.inr rfl))
      have hKc : Nat.card K = 168 := by
        rcases card_overgroup_normalizer_seven_of_card_1344 hQ h64 P K hHK with hc | hc | hc
        · exact (hK21 hc).elim
        · exact hc
        · exact (hKtop (K.eq_top_of_card_eq (hc.trans hQ.symm))).elim
      have hlt : Nat.card K < Nat.card L :=
        lt_of_le_of_ne (Subgroup.card_le_of_le hKL) (fun hc =>
          hsK ((Subgroup.eq_of_le_of_card_ge hKL hc.ge).symm ▸ hsL))
      have hLc : Nat.card L = 1344 := by
        rcases card_overgroup_normalizer_seven_of_card_1344 hQ h64 P L (hHK.trans hKL)
          with hc | hc | hc <;> omega
      exact ⟨s, hsS, L.eq_top_of_card_eq (hLc.trans hQ.symm)⟩
  obtain ⟨s, hsS, hgen⟩ := hpair
  let q (i : Fin 2) := if i = 0 then t else s
  have hrange : Set.range q = ({t} ∪ {s} : Set Q) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = 0
      · exact Or.inl (ite_eq_left hi)
      · exact Or.inr (ite_eq_right hi)
    · rintro (rfl | rfl)
      · exact ⟨0, ite_eq_left rfl⟩
      · exact ⟨1, ite_eq_right (by decide)⟩
  refine ⟨q, ?_, hrange.symm ▸ hgen⟩
  intro i
  by_cases hi : i = 0
  · simpa only [q, ite_eq_left hi] using htS
  · simpa only [q, ite_eq_right hi] using hsS

end Erdos1160

/-- info: 'Erdos1160.exists_two_binary_generators_over_normalizer_of_card_1344' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_two_binary_generators_over_normalizer_of_card_1344

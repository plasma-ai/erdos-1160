module

public import Erdos1160.SharedFiveLineScreen
import all Erdos1160.PrimeSquareLineMultiplicity
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Shared elements of a Sylow subgroup of order 25

Suppose that each nontrivial intersection lies in six Sylow subgroups.
Counting fixed points for conjugation by one Sylow subgroup determines
the number of shared elements modulo five. Nonidentity elements of each
intersection contribute in blocks of four.
-/

@[expose] public section

open Subgroup MulAction Finset

namespace Erdos1160.SeedFourteen

local instance sharedElementsPrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

variable {G : Type} [Group G] [Finite G]

def SharedFiveElements (P : Sylow 5 G) : Set P :=
  {z | z ≠ 1 ∧ ∃ Q : Sylow 5 G, Q ≠ P ∧ (z : G) ∈ Q}

theorem shared_intersection_card (hP : ∀ S : Sylow 5 G, Nat.card S = 25)
    {P Q : Sylow 5 G} (hne : P ≠ Q) {z : G} (hz : z ≠ 1) (hzP : z ∈ P) (hzQ : z ∈ Q) :
    Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 5 := by
  let L := P.toSubgroup ⊓ Q.toSubgroup
  have hd := card_dvd_of_le (show L ≤ P.toSubgroup from inf_le_left)
  rw [hP P] at hd
  have hneL : L ≠ P.toSubgroup := by
    intro he
    exact hne (Sylow.ext (eq_of_le_of_card_ge (he.ge.trans inf_le_right)
      ((hP Q).trans (hP P).symm).le))
  have hlt : Nat.card L < 25 :=
    (card_lt_of_lt (lt_of_le_of_ne (show L ≤ P.toSubgroup from inf_le_left) hneL)).trans_eq (hP P)
  have hbot : Nat.card L ≠ 1 := fun h =>
    hz (Subgroup.mem_bot.mp (L.eq_bot_of_card_eq h ▸ (show z ∈ L from ⟨hzP, hzQ⟩)))
  exact (by decide : ∀ d ∈ (25 : ℕ).divisors, d ≠ 1 → d < 25 → d = 5) _
    (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hbot hlt

theorem shared_five_generator_of_card (hP : ∀ S : Sylow 5 G, Nat.card S = 25)
    (P : Sylow 5 G)
    (z : P) (hz : z ≠ 1) (Q : Sylow 5 G) (hQP : Q ≠ P) (hQ : (z : G) ∈ Q) :
    let L := P.toSubgroup ⊓ Q.toSubgroup
    zpowers (z : G) = L ∧ Nat.card L = 5 := by
  have hz' : (z : G) ≠ 1 := fun he => hz (Subtype.ext he)
  have hc := shared_intersection_card hP hQP.symm hz' z.property hQ
  let L := P.toSubgroup ⊓ Q.toSubgroup
  have hle : zpowers (z : G) ≤ L := zpowers_le.mpr ⟨z.property, hQ⟩
  have hd : orderOf (z : G) ∣ 5 :=
    (L.orderOf_dvd_natCard (show (z : G) ∈ L from ⟨z.property, hQ⟩)).trans hc.dvd
  have ho := ((Nat.dvd_prime Nat.prime_five).mp hd).resolve_left
    (fun he => hz' (orderOf_eq_one_iff.mp he))
  exact ⟨eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, ho, hc]), hc⟩

theorem four_dvd_card_shared_of_card (hP : ∀ S : Sylow 5 G, Nat.card S = 25)
    (P : Sylow 5 G) :
    4 ∣ Nat.card (SharedFiveElements P) := by
  classical
  let X := SharedFiveElements P
  let := Fintype.ofFinite X
  let line (w : X) := zpowers (w.val : G)
  have hfiber (z : X) : (univ.filter fun w => line w = line z).card = 4 := by
    obtain ⟨hz, Q, hQP, hzQ⟩ := z.property
    obtain ⟨he, hL⟩ := shared_five_generator_of_card hP P z.val hz Q hQP hzQ
    let L := line z
    have hLP : L ≤ P.toSubgroup := he.le.trans inf_le_left
    have hLQ : L ≤ Q.toSubgroup := he.le.trans inf_le_right
    have h5 : Nat.card L = 5 := (congrArg (fun H : Subgroup G => Nat.card H) he).trans hL
    let F := {w : X // line w = line z}
    let B := {a : L // a ≠ 1}
    let e : F ≃ B := {
      toFun w := ⟨⟨(w.val.val : G), w.property.le (mem_zpowers (w.val.val : G))⟩,
        fun hh => w.val.property.1 (Subtype.ext (congrArg (fun v : L => (v : G)) hh))⟩
      invFun a := by
        let y : P := ⟨(a.val : G), hLP a.val.property⟩
        have hy : y ≠ 1 := fun hh => a.property (Subtype.ext (congrArg (fun v : P => (v : G)) hh))
        let w : X := ⟨y, hy, Q, hQP, hLQ a.val.property⟩
        exact ⟨w,
          (shared_five_generator_of_card hP P y hy Q hQP (hLQ a.val.property)).1.trans he.symm⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    have hB := Set.ncard_compl ({1} : Set L)
    rw [Set.ncard_singleton, h5] at hB
    have hB' : Nat.card B = 4 := by
      change Nat.card ↥(({1} : Set L)ᶜ) = 4
      exact hB
    have hh := (Nat.card_congr e).trans hB'
    simpa [F, Nat.card_eq_fintype_card, Fintype.card_subtype] using hh
  rw [Nat.card_eq_fintype_card]
  change 4 ∣ (univ : Finset X).card
  rw [Finset.card_eq_sum_card_image line]
  apply dvd_sum
  intro s hs
  obtain ⟨z, _, rfl⟩ := mem_image.mp hs
  rw [hfiber]

theorem shared_five_count_constraints (hP : ∀ S : Sylow 5 G, Nat.card S = 25)
    (P : Sylow 5 G)
    (hcount : ∀ Q : Sylow 5 G, P ≠ Q → Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 5 →
      Nat.card (Sylow 5 (normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G))) = 6) :
    let a := Nat.card (SharedFiveElements P)
    a ≤ 24 ∧ 4 ∣ a ∧ 25 ∣ 24 + 5 * a + Nat.card (Sylow 5 G) := by
  dsimp only
  classical
  let : Fintype P := Fintype.ofFinite P
  let : ∀ z : P, Fintype (fixedBy (Sylow 5 G) z) := fun _ => Fintype.ofFinite _
  let := Fintype.ofFinite (orbitRel.Quotient P (Sylow 5 G))
  let E := (univ : Finset P).filter (· ∈ SharedFiveElements P)
  let A := (univ : Finset P).erase 1
  have hE : E.card = Nat.card (SharedFiveElements P) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hEA : E ⊆ A := fun z hz => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.1, mem_univ _⟩
  have hs (z : P) (S : Sylow 5 G) : S ∈ fixedBy (Sylow 5 G) z ↔ (z : G) ∈ S := by
    change (z.val • S = S) ↔ _
    rw [Sylow.smul_eq_iff_mem_normalizer]
    constructor
    · intro h
      have hm : (z : G) ∈ P.toSubgroup ⊓ normalizer (S : Set G) := ⟨z.property, h⟩
      rw [P.isPGroup'.inf_normalizer_sylow S] at hm
      exact hm.2
    · exact fun h => S.le_normalizer h
  let f (z : P) := Fintype.card (fixedBy (Sylow 5 G) z)
  have h₆ (z : P) (hze : z ∈ E) : f z = 6 := by
    obtain ⟨hz, Q, hQP, hzQ⟩ := (Finset.mem_filter.mp hze).2
    obtain ⟨he, hL⟩ := shared_five_generator_of_card hP P z hz Q hQP hzQ
    let L := P.toSubgroup ⊓ Q.toSubgroup
    have heq (S : Sylow 5 G) : S ∈ fixedBy (Sylow 5 G) z ↔ L ≤ S.toSubgroup :=
      (hs z S).trans ((zpowers_le (g := (z : G))).symm.trans (by rw [he]))
    have hc := (Nat.card_congr (Equiv.subtypeEquivRight heq)).trans
      (PrimeSquareLineGraph.overgroups_card P (show L ≤ P.toSubgroup from inf_le_left) hP)
    exact Fintype.card_eq_nat_card.trans (hc.trans (hcount Q hQP.symm hL))
  have h₁ (z : P) (hz : z ∈ A \ E) : f z = 1 := by
    obtain ⟨ha, he⟩ := Finset.mem_sdiff.mp hz
    have hset : fixedBy (Sylow 5 G) z = {P} := by
      ext S
      rw [hs, Set.mem_singleton_iff]
      refine ⟨fun hzS => ?_, fun h => h ▸ z.property⟩
      by_contra hn
      exact he (Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_erase.mp ha).1, S, hn, hzS⟩)
    change Fintype.card (fixedBy (Sylow 5 G) z) = 1
    rw [Fintype.card_eq_nat_card, hset, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hone : f 1 = Nat.card (Sylow 5 G) := by
    change Fintype.card (fixedBy (Sylow 5 G) (1 : P)) = Nat.card (Sylow 5 G)
    rw [Fintype.card_eq_nat_card, fixedBy_one_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ]
  have hcardP : Fintype.card P = 25 := Fintype.card_eq_nat_card.trans (hP P)
  have hcardA : A.card = 24 := by
    rw [Finset.card_erase_of_mem (mem_univ (1 : P)), card_univ, Fintype.card_eq_nat_card]
    exact congrArg (· - 1) (hP P)
  have hrest := Finset.sum_sdiff hEA (f := f)
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₆, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, Nat.mul_one, Finset.card_sdiff_of_subset hEA, hcardA] at hrest
  have hsum := sum_card_fixedBy_eq_card_orbits_mul_card_group (G := P) (X := Sylow 5 G)
  change (∑ z : P, f z) = _ at hsum
  have heq : (∑ z ∈ A, f z) + f 1 = ∑ z : P, f z := Finset.sum_erase_add univ f (mem_univ (1 : P))
  have hsum := heq.trans hsum
  rw [hone, hcardP] at hsum
  change (∑ z ∈ A, f z) + Nat.card (Sylow 5 G) = _ at hsum
  have hnum : (24 - E.card + E.card * 6) + Nat.card (Sylow 5 G) = _ :=
    (congrArg (· + Nat.card (Sylow 5 G)) hrest).trans hsum
  have hle := (Finset.card_le_card hEA).trans_eq hcardA
  have hd := four_dvd_card_shared_of_card hP P
  rw [← hE] at hd ⊢
  refine ⟨hle, hd, ?_⟩
  omega

end Erdos1160.SeedFourteen

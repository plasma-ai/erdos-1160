module

public import Erdos1160.FifteenOrderDivisors
public import Erdos1160.FifteenThirtySolvable
public import Erdos1160.FivePointImage
public import Erdos1160.SylowTwoOrbit
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Groups with odd part fifteen and trivial solvable radical

A subgroup of index three or five has solvable core. A trivial solvable
radical makes the action on the cosets of this subgroup faithful. The
Sylow 2 normalizer or the normalizer of an index-two Sylow intersection
then provides a faithful action on five points.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

local instance fifteenRadicalFreePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem divisors_of_fifteen {n : ℕ} (h : n ∣ 15) :
    n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 15 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 15) h
  interval_cases n <;> norm_num at *

private theorem normalCore_eq_bot_of_odd_prime_dvd_index {a p : ℕ}
    (hG : Nat.card G = 2 ^ a * 15)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (H : Subgroup G) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ H.index) :
    H.normalCore = ⊥ := by
  apply hrad _ inferInstance
  by_contra! hn
  let K := H.normalCore
  have hKdiv : Nat.card K ∣ 2 ^ a * 15 := hG ▸ K.card_subgroup_dvd_card
  obtain ⟨b, _, hK⟩ := exists_card_two_pow_mul_fifteen_of_dvd_of_not_solvable hKdiv hn
  have hmul := K.card_mul_index
  rw [hK, hG, mul_right_comm (2 ^ b) 15 K.index] at hmul
  have he := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 15) hmul
  have hdK : p ∣ K.index := hd.trans (Subgroup.index_dvd_of_le H.normalCore_le)
  have hdG : p ∣ 2 ^ a := he ▸ dvd_mul_of_dvd_right hdK _
  exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdG)).resolve_left hp.ne_one)

private theorem index_ne_three_of_radical_free_fifteen {a : ℕ}
    (hG : Nat.card G = 2 ^ a * 15)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (H : Subgroup G) : H.index ≠ 3 := by
  intro hH
  have hcore := normalCore_eq_bot_of_odd_prime_dvd_index hG hrad H Nat.prime_three
    (by decide : 3 ≠ 2) (by rw [hH])
  have hd := card_core_quotient_dvd_factorial H
  rw [hcore, Nat.card_congr QuotientGroup.quotientBot.toEquiv, hH] at hd
  exact (by decide : ¬ 15 ∣ (3 : ℕ).factorial) ((hG ▸ dvd_mul_left _ _).trans hd)

private theorem normalizer_index_five_of_sylow_intersection {a : ℕ}
    (hG : Nat.card G = 2 ^ a * 15) (ha : 2 ≤ a)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) (P Q : Sylow 2 G)
    (hP : ((P : Subgroup G) ⊓ (Q : Subgroup G)).relIndex P = 2)
    (hQ : ((P : Subgroup G) ⊓ (Q : Subgroup G)).relIndex Q = 2) :
    (Subgroup.normalizer (↑((P : Subgroup G) ⊓ (Q : Subgroup G)) : Set G)).index = 5 := by
  let R := (P : Subgroup G) ⊓ (Q : Subgroup G)
  let M := Subgroup.normalizer (R : Set G)
  have hPorder := sylow_card_index_of_card_eq_prime_pow_mul P hG (by decide)
  have hRP : R ≤ (P : Subgroup G) := inf_le_left
  have hRQ : R ≤ (Q : Subgroup G) := inf_le_right
  have hPM : (P : Subgroup G) ≤ M :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hRP).mp (Subgroup.normal_of_index_eq_two hP)
  have hQM : (Q : Subgroup G) ≤ M :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hRQ).mp (Subgroup.normal_of_index_eq_two hQ)
  have hRcard : Nat.card R * 2 = 2 ^ a := by
    have h := (R.subgroupOf (P : Subgroup G)).card_mul_index
    change (R.subgroupOf (P : Subgroup G)).index = 2 at hP
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRP).toEquiv, hP, hPorder.1] at h
  have hRbot : R ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hRcard
    have hpow : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    omega
  have hMtop : M ≠ ⊤ := by
    intro h
    let : Group.IsNilpotent R := (P.isPGroup'.to_le hRP).isNilpotent
    exact hRbot (hrad R (Subgroup.normalizer_eq_top_iff.mp h) inferInstance)
  have hMne1 : M.index ≠ 1 := fun h => hMtop (Subgroup.index_eq_one.mp h)
  have hMne3 := index_ne_three_of_radical_free_fifteen hG hrad M
  have hMne15 : M.index ≠ 15 := by
    intro h
    have hPM' : (P : Subgroup G) = M :=
      Subgroup.eq_of_index_dvd_index hPM (by rw [hPorder.2, h])
    have hQP : (Q : Subgroup G) ≤ (P : Subgroup G) := hPM'.symm ▸ hQM
    have hQP' : (P : Subgroup G) = Q := Q.is_maximal' P.isPGroup' hQP
    have hi := hP
    change R.relIndex (P : Subgroup G) = 2 at hi
    rw [show R = (P : Subgroup G) from inf_eq_left.mpr hQP'.le, Subgroup.relIndex_self] at hi
    contradiction
  have hm : M.index ∣ 15 := hPorder.2 ▸ Subgroup.index_dvd_of_le hPM
  exact ((divisors_of_fifteen hm).resolve_left hMne1).resolve_left hMne3 |>.resolve_right hMne15

/-- A nonsolvable group of order `2^a * 15` with trivial solvable radical
is isomorphic to the alternating or symmetric group on five points. -/
theorem nonempty_mulEquiv_alternating_or_symmetric_five_of_card_two_pow_mul_fifteen {a : ℕ}
    (hG : Nat.card G = 2 ^ a * 15) (hn : ¬ Group.IsSolvable G)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) ∨ Nonempty (G ≃* Perm (Fin 5)) := by
  let P : Sylow 2 G := Classical.choice inferInstance
  have ha : 2 ≤ a := by
    by_contra! h
    apply hn
    apply isSolvable_of_card_fifteen_or_thirty
    interval_cases a
    · exact Or.inl hG
    · exact Or.inr hG
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P hG (by decide)
  have hd : Nat.card (Sylow 2 G) ∣ 15 := hP.2 ▸ P.card_dvd_index
  obtain ⟨H, hH⟩ : ∃ H : Subgroup G, H.index = 5 := by
    rcases divisors_of_fifteen hd with hc | hc | hc | hc
    · let : Subsingleton (Sylow 2 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
      let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
      have hbot := hrad P P.normal_of_subsingleton inferInstance
      have hpc := hP.1
      rw [hbot, Subgroup.card_bot] at hpc
      have hpow : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
      omega
    · exact (index_ne_three_of_radical_free_fifteen hG hrad (Subgroup.normalizer (P : Set G))
        (P.card_eq_index_normalizer.symm.trans hc)).elim
    · exact ⟨Subgroup.normalizer (P : Set G), P.card_eq_index_normalizer.symm.trans hc⟩
    · have hm : Nat.card (Sylow 2 G) ≡ 3 [MOD 4] := by
        rw [hc]
        decide
      obtain ⟨Q, hP', hQ'⟩ := exists_sylow_inf_relIndex_eq_two_of_card_modEq_three P hm
      exact ⟨_, normalizer_index_five_of_sylow_intersection hG ha hrad P Q hP' hQ'⟩
  have hcore := normalCore_eq_bot_of_odd_prime_dvd_index hG hrad H Nat.prime_five
    (by decide : 5 ≠ 2) (by rw [hH])
  let X := G ⧸ H
  let f := toPermHom G X
  have hf : Function.Injective f := f.ker_eq_bot_iff.mp (H.normalCore_eq_ker.symm.trans hcore)
  let e : X ≃ Fin 5 := (Finite.equivFin X).trans (finCongr (H.index_eq_card.symm.trans hH))
  have hsixty : 60 ∣ Nat.card G := by
    rw [hG, show 60 = 2 ^ 2 * 15 by decide]
    exact mul_dvd_mul (pow_dvd_pow 2 ha) dvd_rfl
  exact nonempty_mulEquiv_alternating_or_symmetric_five_of_sixty_dvd_card hsixty
    (e.permCongrHom.toMonoidHom.comp f) (e.permCongrHom.injective.comp hf)

end Erdos1160

/-- info: 'Erdos1160.nonempty_mulEquiv_alternating_or_symmetric_five_of_card_two_pow_mul_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonempty_mulEquiv_alternating_or_symmetric_five_of_card_two_pow_mul_fifteen

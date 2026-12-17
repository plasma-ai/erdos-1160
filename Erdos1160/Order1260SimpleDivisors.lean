module

public import Erdos1160.Order1260FifteenNormalizer
public import Erdos1160.SimpleOrderSixty

import all Erdos1160.OrderThreeHundredSixtyRadicalFree
import Erdos1160.OrderOneHundredEightyPermutationImage
import Erdos1160.OrderThreeHundredFifteen
import Erdos1160.SimpleAbelianSylowTransfer

/-!
# Nonabelian simple divisors of order 1260

The Sylow seven action and transfer rule out every nonabelian simple divisor
with a factor seven. The Sylow five action then leaves order sixty.
-/

@[expose] public section

open CategoryTheory Equiv Subgroup
open scoped IsMulCommutative

namespace Erdos1160

universe u

variable {G : Type u} [Group G] [Finite G]

private theorem sylow_ne_top_of_not_solvable {p : ℕ} [Fact p.Prime]
    (hns : ¬ Group.IsSolvable G) (P : Sylow p G) : (P : Subgroup G) ≠ ⊤ := by
  intro hP
  let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  let : Group.IsSolvable (⊤ : Subgroup G) := hP ▸ (inferInstance : Group.IsSolvable P)
  exact hns (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := G)).toMonoidHom)
    (Subgroup.topEquiv (G := G)).surjective)

private theorem prime_sylow_normalizer_le_centralizer_of_coprime {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hP : Nat.card P = p)
    (hcop : (Nat.card (normalizer (P : Set G))).Coprime (p - 1)) :
    normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : Finite (MulAut P) :=
    Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let N := normalizer (P : Set G)
  let f := (P : Subgroup G).normalizerMonoidHom
  have haut : Nat.card (MulAut P) = p - 1 := by
    rw [IsCyclic.card_mulAut, hP, Nat.totient_prime (Fact.out : p.Prime)]
  intro x hx
  let z : N := ⟨x, hx⟩
  have hd : orderOf (f z) ∣ Nat.card N :=
    (orderOf_map_dvd f z).trans (orderOf_dvd_natCard z)
  have he : orderOf (f z) ∣ p - 1 := haut ▸ orderOf_dvd_natCard (f z)
  have hz : z ∈ f.ker := MonoidHom.mem_ker.mpr
    (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hd he))
  change z ∈ (P : Subgroup G).normalizerMonoidHom.ker at hz
  rw [Subgroup.normalizerMonoidHom_ker] at hz
  exact hz

section Simple

variable [IsSimpleGroup G]

private theorem false_of_unique_prime_sylow {p : ℕ} [Fact p.Prime]
    (hns : ¬ Group.IsSolvable G) (P : Sylow p G) (hP : Nat.card P = p)
    (hcount : Nat.card (Sylow p G) = 1) : False := by
  let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hcount.le
  let : (P : Subgroup G).Normal := P.normal_of_subsingleton
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) with h | h
  · rw [h, Subgroup.card_bot] at hP
    exact (Fact.out : p.Prime).ne_one hP.symm
  · exact sylow_ne_top_of_not_solvable hns P h

private theorem false_of_coprime_prime_sylow_normalizer {p : ℕ} [Fact p.Prime]
    (hns : ¬ Group.IsSolvable G) (P : Sylow p G) (hP : Nat.card P = p)
    (hcop : (Nat.card (normalizer (P : Set G))).Coprime (p - 1)) : False := by
  let : IsCyclic P := isCyclic_of_prime_card hP
  let N := normalizer (P : Set G)
  have hcentral : N ≤ centralizer (P : Set G) :=
    prime_sylow_normalizer_le_centralizer_of_coprime P hP hcop
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) p (hP.symm ▸ dvd_rfl)
  have hzc : (z : G) ∈ centralizer (N : Set G) := by
    intro x hx
    exact (Subgroup.mem_centralizer_iff.mp (hcentral hx) z z.property).symm
  have h1 := eq_one_of_centralizes_abelian_sylow_normalizer P
    (sylow_ne_top_of_not_solvable hns P) z.property hzc
  have hz1 : z = 1 := Subtype.ext h1
  exact (Fact.out : p.Prime).ne_one (hz.symm.trans (hz1 ▸ orderOf_one))

private theorem false_of_exactly_one_factor_two (hns : ¬ Group.IsSolvable G)
    {m : ℕ} (hG : Nat.card G = 2 * m) (hm : ¬ 2 ∣ m) : False := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  have hP : Nat.card P = 2 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (by simpa using hG) hm).1
  exact false_of_coprime_prime_sylow_normalizer hns P hP (by simp)

private theorem simple_sylow_action_injective {p : ℕ} [Fact p.Prime]
    (hP : ∀ P : Sylow p G, Nat.card P = p) (hcount : 1 < Nat.card (Sylow p G)) :
    Function.Injective (MulAction.toPermHom G (Sylow p G)) := by
  let f := MulAction.toPermHom G (Sylow p G)
  have hn := not_dvd_card_sylow_action_ker_of_card_eq_prime hP hcount
  apply f.ker_eq_bot_iff.mp
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right fun h => ?_
  apply hn
  change p ∣ Nat.card f.ker
  rw [h, Subgroup.card_top]
  exact (hP default) ▸ (default : Sylow p G).toSubgroup.card_subgroup_dvd_card

omit [Finite G] in
private theorem sign_eq_one_of_simple_of_two_lt_card {X : Type*} [Fintype X] [DecidableEq X]
    (hG : 2 < Nat.card G) (f : G →* Perm X) (x : G) : Perm.sign (f x) = 1 := by
  let s := Perm.sign.comp f
  have hker : s.ker = ⊤ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal s.ker).resolve_left fun h => ?_
    have hd := Subgroup.card_dvd_of_injective s (s.ker_eq_bot_iff.mp h)
    rw [Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int] at hd
    exact (not_le_of_gt hG) (Nat.le_of_dvd (by decide) hd)
  have hx : x ∈ s.ker := by
    rw [hker]
    exact Subgroup.mem_top x
  exact MonoidHom.mem_ker.mp hx

private theorem false_of_simple_order315 (hG : Nat.card G = 315) : False := by
  obtain ⟨P, hPn, hP⟩ := exists_normal_seven_of_card_three_hundred_fifteen hG
  let : P.Normal := hPn
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P with h | h
  · rw [h, Subgroup.card_bot] at hP
    contradiction
  · rw [h, Subgroup.card_top, hG] at hP
    contradiction

set_option maxRecDepth 4000 in
private theorem seven_not_dvd_card_of_simple_dvd_1260 (hns : ¬ Group.IsSolvable G)
    (hdiv : Nat.card G ∣ 1260) : ¬ 7 ∣ Nat.card G := by
  intro h7
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  obtain ⟨m, hG⟩ := h7
  have hm : m ∣ 180 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp (hG ▸ hdiv)
  have hm7 : ¬ 7 ∣ m := fun h => (by decide : ¬ 7 ∣ 180) (h.trans hm)
  have hs (Q : Sylow 7 G) : Nat.card Q = 7 ∧ Q.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (by simpa using hG) hm7
  have hdivm : Nat.card (Sylow 7 G) ∣ m := (hs P).2 ▸ P.card_dvd_index
  have hdiv180 := hdivm.trans hm
  have hcases : ∀ d : Fin 181, (d : ℕ) ∣ 180 → (d : ℕ) ≡ 1 [MOD 7] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 15 ∨ (d : ℕ) = 36 := by decide +kernel
  have hc : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 15 ∨
      Nat.card (Sylow 7 G) = 36 :=
    hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdiv180)⟩ hdiv180
      (card_sylow_modEq_one 7 G)
  rcases hc with h | h | h
  · exact false_of_unique_prime_sylow hns P (hs P).1 h
  · let M := normalizer (P : Set G)
    have hgt : 2 < Nat.card G := (by decide : 2 < 7).trans_le
      ((hs P).1 ▸ Subgroup.card_le_card_group (P : Subgroup G))
    let e : Sylow 7 G ≃ Fin 15 := (Finite.equivFin _).trans (finCongr h)
    have hM294 : Nat.card M ∣ 294 := normalizer_seven_dvd_of_faithful_even_fifteen_sylows
      (fun Q => (hs Q).1) e
      (simple_sylow_action_injective (fun Q => (hs Q).1) (by rw [h]; decide))
      (sign_eq_one_of_simple_of_two_lt_card hgt
        (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (Sylow 7 G)))) P
    have hMprod : Nat.card M * 15 = Nat.card G := by
      rw [← h, P.card_eq_index_normalizer]
      exact M.card_mul_index
    have hM84 : Nat.card M ∣ 84 := by
      apply (Nat.mul_dvd_mul_iff_right (by decide : 0 < 15)).mp
      rw [hMprod]
      exact hdiv
    have hM7 : 7 ∣ Nat.card M := (hs P).1 ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer
    have hMcases : ∀ d : Fin 85, (d : ℕ) ∣ 84 → (d : ℕ) ∣ 294 → 7 ∣ (d : ℕ) →
        (d : ℕ) = 7 ∨ (d : ℕ) = 14 ∨ (d : ℕ) = 21 ∨ (d : ℕ) = 42 := by decide +kernel
    have hMc : Nat.card M = 7 ∨ Nat.card M = 14 ∨ Nat.card M = 21 ∨ Nat.card M = 42 :=
      hMcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hM84)⟩ hM84 hM294 hM7
    rcases hMc with hm' | hm' | hm' | hm'
    · exact false_of_coprime_prime_sylow_normalizer hns P (hs P).1 (by rw [hm']; decide)
    · exact false_of_exactly_one_factor_two hns (m := 105) (by omega) (by decide)
    · exact false_of_simple_order315 (G := G) (by omega)
    · exact false_of_exactly_one_factor_two hns (m := 315) (by omega) (by decide)
  · let M := normalizer (P : Set G)
    have hMprod : Nat.card M * 36 = Nat.card G := by
      rw [← h, P.card_eq_index_normalizer]
      exact M.card_mul_index
    have hM35 : Nat.card M ∣ 35 := by
      apply (Nat.mul_dvd_mul_iff_right (by decide : 0 < 36)).mp
      rw [hMprod]
      exact hdiv
    exact false_of_coprime_prime_sylow_normalizer hns P (hs P).1
      ((by decide : Nat.Coprime 35 (7 - 1)).coprime_dvd_left hM35)

/-- A nonsolvable simple group whose order divides 1260 has order sixty. -/
theorem card_eq_sixty_of_simple_dvd_1260 (hns : ¬ Group.IsSolvable G)
    (hdiv : Nat.card G ∣ 1260) : Nat.card G = 60 := by
  have h7 := seven_not_dvd_card_of_simple_dvd_1260 hns hdiv
  have h180 : Nat.card G ∣ 180 := by
    obtain ⟨a, b, ha, hb, he⟩ := exists_dvd_and_dvd_of_dvd_mul (show Nat.card G ∣ 180 * 7 from hdiv)
    rcases (Nat.dvd_prime Nat.prime_seven).mp hb with h | h
    · rwa [he, h, mul_one]
    · exact (h7 (by rw [he, h]; exact dvd_mul_left _ _)).elim
  by_cases h5 : 5 ∣ Nat.card G
  · let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let P : Sylow 5 G := default
    obtain ⟨m, hG⟩ := h5
    have hm : m ∣ 36 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp (hG ▸ h180)
    have hs (Q : Sylow 5 G) : Nat.card Q = 5 ∧ Q.index = m :=
      sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (by simpa using hG)
        (fun h => (by decide : ¬ 5 ∣ 36) (h.trans hm))
    have hdivm : Nat.card (Sylow 5 G) ∣ m := (hs P).2 ▸ P.card_dvd_index
    have hd := hdivm.trans hm
    have hcases : ∀ d : Fin 37, (d : ℕ) ∣ 36 → (d : ℕ) ≡ 1 [MOD 5] →
        (d : ℕ) = 1 ∨ (d : ℕ) = 6 ∨ (d : ℕ) = 36 := by decide +kernel
    have hc : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 ∨
        Nat.card (Sylow 5 G) = 36 :=
      hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 5 G)
    rcases hc with h | h | h
    · exact (false_of_unique_prime_sylow hns P (hs P).1 h).elim
    · let u := MulAction.toPermHom G (Sylow 5 G)
      let e : Sylow 5 G ≃ Fin 6 := (Finite.equivFin _).trans (finCongr h)
      let f := e.permCongrHom.toMonoidHom.comp u
      have hf : Function.Injective f := e.permCongrHom.injective.comp
        (simple_sylow_action_injective (fun Q => (hs Q).1) (by rw [h]; decide))
      have hfm := Nat.card_congr (MonoidHom.ofInjective hf).toEquiv
      have h6 : 6 ∣ m := h ▸ hdivm
      have hmcases : ∀ d : Fin 37, (d : ℕ) ∣ 36 → 6 ∣ (d : ℕ) →
          (d : ℕ) = 6 ∨ (d : ℕ) = 12 ∨ (d : ℕ) = 18 ∨ (d : ℕ) = 36 := by decide +kernel
      have hR : Nat.card f.range = 180 ∨ Nat.card f.range = 90 ∨
          Nat.card f.range = 60 ∨ Nat.card f.range = 30 := by
        have hc : m = 6 ∨ m = 12 ∨ m = 18 ∨ m = 36 :=
          hmcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hm)⟩ hm h6
        rcases hc with hc | hc | hc | hc <;> omega
      exact hfm.trans (mulEquiv_alternating_five_of_perm_six_image f.range hR).1
    · let M := normalizer (P : Set G)
      have hMprod : Nat.card M * 36 = Nat.card G := by
        rw [← h, P.card_eq_index_normalizer]
        exact M.card_mul_index
      have hM5 : Nat.card M ∣ 5 := by
        apply (Nat.mul_dvd_mul_iff_right (by decide : 0 < 36)).mp
        rw [hMprod]
        exact h180
      exact (false_of_coprime_prime_sylow_normalizer hns P (hs P).1
        ((by decide : Nat.Coprime 5 (5 - 1)).coprime_dvd_left hM5)).elim
  · exact (hns (isSolvable_of_card_dvd_seventy_two
      ((dvd_seventy_two_of_dvd_three_hundred_sixty (h180.trans (by decide)) h5)))).elim

end Simple

/-- Every nonsolvable group whose order divides 1260 has order divisible by sixty. -/
theorem sixty_dvd_card_of_nonsolvable_dvd_1260 (hdiv : Nat.card G ∣ 1260)
    (hns : ¬ Group.IsSolvable G) : 60 ∣ Nat.card G := by
  have key (n : ℕ) : ∀ H : FiniteGrp.{u}, Nat.card H = n → n ∣ 1260 →
      ¬ Group.IsSolvable H → 60 ∣ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H hH hd hn
      let : Nontrivial H := (subsingleton_or_nontrivial H).resolve_left fun hs => by
        let : Subsingleton H := hs
        exact hn inferInstance
      by_cases hex : ∃ N : Subgroup H, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
      · obtain ⟨N, hN, hbot, htop⟩ := hex
        let : N.Normal := hN
        have hdN : Nat.card N ∣ n := hH ▸ N.card_subgroup_dvd_card
        have hdQ : Nat.card (H ⧸ N) ∣ n := hH ▸ N.card_quotient_dvd_card
        by_cases hs : Group.IsSolvable N
        · have hnQ : ¬ Group.IsSolvable (H ⧸ N) := fun hQ =>
            hn ((Group.isSolvable_iff_subgroup_quotient N).mpr ⟨hs, hQ⟩)
          have hmul : Nat.card N * Nat.card (H ⧸ N) = n :=
            (N.index_eq_card ▸ N.card_mul_index).trans hH
          have hlt : Nat.card (H ⧸ N) < n := by
            have hNcard := N.one_lt_card_iff_ne_bot.mpr hbot
            have hQpos : 0 < Nat.card (H ⧸ N) := Nat.card_pos
            simpa only [one_mul] using (Nat.mul_lt_mul_of_pos_right hNcard hQpos).trans_eq hmul
          exact (ih (Nat.card (H ⧸ N)) hlt (FiniteGrp.of (H ⧸ N)) rfl (hdQ.trans hd) hnQ).trans hdQ
        · have hlt := (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr htop)).trans_eq
            (Subgroup.card_top.trans hH)
          exact (ih (Nat.card N) hlt (FiniteGrp.of N) rfl (hdN.trans hd) hs).trans hdN
      · let : IsSimpleGroup H := by
          constructor
          intro N hN
          by_cases h : N = ⊥
          · exact Or.inl h
          · right
            by_contra h'
            exact hex ⟨N, hN, h, h'⟩
        have he : 60 = n := (card_eq_sixty_of_simple_dvd_1260 hn (hH.symm ▸ hd)).symm.trans hH
        exact he ▸ dvd_rfl
  exact key (Nat.card G) (FiniteGrp.of G) rfl hdiv hns

end Erdos1160

/-- info: 'Erdos1160.card_eq_sixty_of_simple_dvd_1260' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_eq_sixty_of_simple_dvd_1260

/-- info: 'Erdos1160.sixty_dvd_card_of_nonsolvable_dvd_1260' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sixty_dvd_card_of_nonsolvable_dvd_1260

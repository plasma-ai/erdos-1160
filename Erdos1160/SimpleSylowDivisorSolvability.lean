module

public import Erdos1160.Order792Sylow
public import Mathlib.GroupTheory.Solvable
import all Erdos1160.Order1260SimpleDivisors

/-!
# Excluding nonsolvable simple divisors by their Sylow actions

A nonsolvable simple group acts faithfully on each nontrivial Sylow conjugacy
class. In degree `p + 1`, the normalizer of a subgroup of order `p` embeds in
a permutation normalizer of order dividing `p * (p - 1)`.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- Necessary conditions on the number of Sylow subgroups in a nonsolvable simple group. -/
def simpleSylowCountConditions (n p d : ℕ) : Prop :=
  1 < d ∧ n ∣ d.factorial ∧ (n.factorization p = 1 →
    ¬ (n / d).Coprime (p - 1) ∧ (d = p + 1 → n / d ∣ p * (p - 1)))

/-- A prime divisor supplies a Sylow count satisfying the simple-group restrictions. -/
theorem exists_simple_sylow_count {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) {n p : ℕ} (hG : Nat.card G = n) (hp : p ∈ n.primeFactors) :
    ∃ d ∈ (n / p ^ n.factorization p).divisors,
      d ≡ 1 [MOD p] ∧ simpleSylowCountConditions n p d := by
  classical
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  let P : Sylow p G := default
  let X := Sylow p G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let N := normalizer (P : Set G)
  let d := Nat.card X
  have hP : Nat.card P = p ^ n.factorization p := by rw [P.card_eq_multiplicity, hG]
  have hindex : P.index = n / p ^ n.factorization p := by
    rw [P.toSubgroup.index_eq_card_div, hP, hG]
  have hN : Nat.card N = n / d := by
    have hmul : Nat.card N * d = n := by
      rw [show d = N.index from P.card_eq_index_normalizer, card_mul_index, hG]
    rw [← hmul, Nat.mul_div_cancel _ (Nat.card_pos : 0 < Nat.card X)]
  have hnormalizer : N ≠ ⊤ := by
    intro ht
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | hb
    · exact P.ne_bot_of_dvd_card (hG.symm ▸ Nat.dvd_of_mem_primeFactors hp) hb
    · exact sylow_ne_top_of_not_solvable hns P hb
  have hd : 1 < d := by
    rw [show d = N.index from P.card_eq_index_normalizer]
    exact one_lt_index_of_ne_top hnormalizer
  have hker : f.ker ≤ N := by
    intro x hx
    exact Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun v : Perm X => v P) (MonoidHom.mem_ker.mp hx))
  have hf : Function.Injective f := f.ker_eq_bot_iff.mp
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right fun h => hnormalizer (top_unique (h ▸ hker)))
  refine ⟨d, Nat.mem_divisors.mpr ⟨hindex ▸ P.card_dvd_index, hindex ▸ P.toSubgroup.index_ne_zero_of_finite⟩,
    card_sylow_modEq_one p G, hd, ?_, ?_⟩
  · have h := card_dvd_of_injective f hf
    rwa [Nat.card_perm, hG] at h
  intro he
  have hcard : Nat.card P = p := by rw [hP, he, pow_one]
  refine ⟨fun h => false_of_coprime_prime_sylow_normalizer hns P hcard (hN.symm ▸ h), ?_⟩
  intro hs
  let C := P.toSubgroup.map f
  have hC : Nat.card C = p := (card_map_of_injective hf).trans hcard
  have hX : Fintype.card X = p + 1 := Nat.card_eq_fintype_card.symm.trans hs
  rw [← hN, ← card_map_of_injective (K := N) hf]
  exact (card_dvd_of_le (le_normalizer_map f (H := P.toSubgroup))).trans
    (card_normalizer_prime_perm_succ_dvd (Fact.out : p.Prime) hX C hC)

/-- If all simple groups of divisor orders are solvable, every group of the given order is solvable. -/
theorem isSolvable_of_simple_divisor_orders {n : ℕ}
    (hs : ∀ H : FiniteGrp.{0}, Nat.card H ∣ n → IsSimpleGroup H → Group.IsSolvable H)
    (G : FiniteGrp.{0}) (hG : Nat.card G = n) : Group.IsSolvable G := by
  classical
  have aux : ∀ m : ℕ, ∀ H : FiniteGrp.{0}, Nat.card H = m → m ∣ n → Group.IsSolvable H := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H hH hm
      rcases subsingleton_or_nontrivial H with ht | ht
      · let : Subsingleton H := ht
        infer_instance
      let : Nontrivial H := ht
      by_cases hsimple : IsSimpleGroup H
      · exact hs H (hH.symm ▸ hm) hsimple
      obtain ⟨N, hnormal, hb, htop⟩ : ∃ N : Subgroup H, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra hn
        exact hsimple ⟨fun K hK => by
          by_contra hk
          push Not at hk
          exact hn ⟨K, hK, hk.1, hk.2⟩⟩
      let : N.Normal := hnormal
      have hsmall : Nat.card N < Nat.card H := by
        rw [← N.card_mul_index]
        exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (one_lt_index_of_ne_top htop)
      have hquot : Nat.card (H ⧸ N) < Nat.card H := by
        rw [card_eq_card_quotient_mul_card_subgroup N]
        exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (N.one_lt_card_iff_ne_bot.mpr hb)
      have hqd : Nat.card (H ⧸ N) ∣ Nat.card H := ⟨Nat.card N, card_eq_card_quotient_mul_card_subgroup N⟩
      let : Group.IsSolvable N := ih _ (hH ▸ hsmall) (FiniteGrp.of N) rfl
        (N.card_subgroup_dvd_card.trans (hH.symm ▸ hm))
      let : Group.IsSolvable (H ⧸ N) := ih _ (hH ▸ hquot) (FiniteGrp.of (H ⧸ N)) rfl
        (hqd.trans (hH.symm ▸ hm))
      exact Group.isSolvable_of_subgroup_quotient N
  exact aux n G hG (dvd_refl n)

end Erdos1160

/-- info: 'Erdos1160.exists_simple_sylow_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_simple_sylow_count

/-- info: 'Erdos1160.isSolvable_of_simple_divisor_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSolvable_of_simple_divisor_orders

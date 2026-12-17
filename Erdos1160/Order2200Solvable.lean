module

public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.ElevenCycleNormalizerTwelve
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.SylowCore
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Solvability at order 2200

A nonsolvable simple group at this order would act faithfully on eleven
Sylow five subgroups. The normalizer of a Sylow eleven subgroup has order
22. On adjoining a fixed point, its image contains an odd permutation.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem order2200_simple_contradiction (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 2200) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 5 G := default
  let Q : Sylow 11 G := default
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 88) hG (by decide)
  have hQ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 200) hG (by decide)
  have h5div : Nat.card (Sylow 5 G) ∣ 88 := hP.2 ▸ P.card_dvd_index
  have h11div : Nat.card (Sylow 11 G) ∣ 200 := hQ.2 ▸ Q.card_dvd_index
  have h5test : ∀ d ∈ (88 : ℕ).divisors, d ≡ 1 [MOD 5] → d = 1 ∨ d = 11 := by decide +kernel
  have h11test : ∀ d ∈ (200 : ℕ).divisors, d ≡ 1 [MOD 11] → d = 1 ∨ d = 100 := by decide +kernel
  have h5 : Nat.card (Sylow 5 G) = 11 := by
    refine (h5test _ (Nat.mem_divisors.mpr ⟨h5div, by decide⟩) (card_sylow_modEq_one 5 G)).resolve_left ?_
    intro h
    let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : P.toSubgroup.Normal := P.normal_of_subsingleton
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | ht
    · exact P.ne_bot_of_dvd_card (hG.symm ▸ (by decide : 5 ∣ 2200)) hb
    · exact sylow_ne_top_of_not_solvable hns P ht
  have h11 : Nat.card (Sylow 11 G) = 100 :=
    (h11test _ (Nat.mem_divisors.mpr ⟨h11div, by decide⟩) (card_sylow_modEq_one 11 G)).resolve_left
      (false_of_unique_prime_sylow hns Q hQ.1)
  let M := normalizer (P : Set G)
  have hindex : M.index = 11 := P.card_eq_index_normalizer.symm.trans h5
  have hcore : M.normalCore = ⊥ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal M.normalCore).resolve_right ?_
    intro ht
    have htop := top_unique (ht ▸ M.normalCore_le)
    rw [htop, Subgroup.index_top] at hindex
    contradiction
  let f := MulAction.toPermHom G (G ⧸ M)
  have hf : Function.Injective f := f.ker_eq_bot_iff.mp (M.normalCore_eq_ker.symm.trans hcore)
  let e : G ⧸ M ≃ Fin 11 := (Finite.equivFin _).trans (finCongr (M.index_eq_card.symm.trans hindex))
  let j : Fin 11 ↪ Fin 12 := Fin.castLEEmb (by decide)
  let u := ((Perm.viaEmbeddingHom j).comp e.permCongrHom.toMonoidHom).comp f
  have hu : Function.Injective u := (Perm.viaEmbeddingHom_injective j).comp (e.permCongrHom.injective.comp hf)
  let N := normalizer (Q : Set G)
  have hN : Nat.card N = 22 := by
    have hprod := N.card_mul_index
    change Nat.card N * (normalizer (Q : Set G)).index = _ at hprod
    rw [← Q.card_eq_index_normalizer, h11, hG] at hprod
    omega
  obtain ⟨b, hb⟩ := exists_odd_mem_order_twenty_two_eleven_normalizer (Fintype.card_fin 12)
    (Q.toSubgroup.map u) (N.map u) ((card_map_of_injective hu).trans hQ.1)
    ((card_map_of_injective hu).trans hN) (le_normalizer_map u)
  obtain ⟨x, _, hx⟩ := b.property
  have he := sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) u x
  rw [hx, hb] at he
  contradiction

/-- Every group whose order divides 2200 is solvable. -/
theorem isSolvable_of_card_dvd_order2200 (G : FiniteGrp.{0}) (hG : Nat.card G ∣ 2200) : Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := Nat.card G) ?_ G rfl
  intro H hH hsimple
  let : IsSimpleGroup H := hsimple
  by_cases he : Nat.card H = 2200
  · exact Classical.byContradiction (order2200_simple_contradiction H he)
  have hcert : ∀ n ∈ (2200 : ℕ).divisors, n ≠ 2200 → n.primeFactors.card ≤ 2 ∨
      (11 ∈ n.primeFactors ∧ n.factorization 11 = 1 ∧
        ∀ d ∈ (n / 11 ^ n.factorization 11).divisors, d ≡ 1 [MOD 11] →
          d = 1 ∨ (n / d).Coprime 10) := by decide +kernel
  rcases hcert _ (Nat.mem_divisors.mpr ⟨hH.trans hG, by decide⟩) he with htwo | ⟨hp, ha, hd⟩
  · exact isSolvable_of_primeFactors_card_le_two H htwo
  by_contra hns
  obtain ⟨d, hdiv, hmod, hgt, _, hcond⟩ := exists_simple_sylow_count hns rfl hp
  rcases hd d hdiv hmod with h | h
  · omega
  · exact (hcond ha).1 h

/-- The nonsolvable subtotal has no contribution at order 2200. -/
theorem gWith_order2200_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 2200 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 2200 ∧ ¬ Group.IsSolvable G} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro G ⟨hG, hns⟩
    exact hns (isSolvable_of_card_dvd_order2200 G (hG.symm ▸ dvd_rfl))
  simp [gWith, he]

end Erdos1160

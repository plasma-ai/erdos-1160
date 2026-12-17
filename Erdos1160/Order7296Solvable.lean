module

public import Erdos1160.Order3648Solvable
public import Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.RepeatedPrimeCycleNormalizer
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order3444Solvable
import Erdos1160.Order792Sylow
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Data.Fintype.Option

/-!
# Solvability at order 7296

In a nonsolvable simple group of this order, the Sylow nineteen normalizer
would have order 76. The faithful action on the Sylow two subgroups would
have degree 19 or 57. In either degree, the normalizer of the resulting
nineteen-cycles is too small in its two-part.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem order7296_sylow_two_degrees (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 7296) [Fact (Nat.Prime 2)] :
    Nat.card (Sylow 2 G) = 19 ∨ Nat.card (Sylow 2 G) = 57 := by
  let Q : Sylow 2 G := default
  have hQ : Nat.card Q = 128 ∧ Q.index = 57 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 7) (k := 57) hG (by decide)
  have hd : Nat.card (Sylow 2 G) ∣ 57 := hQ.2 ▸ Q.card_dvd_index
  have ht : ∀ d ∈ (57 : ℕ).divisors, d = 1 ∨ d = 3 ∨ d = 19 ∨ d = 57 := by decide +kernel
  rcases ht _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h
  · let : Subsingleton (Sylow 2 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : Q.toSubgroup.Normal := Q.normal_of_subsingleton
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal Q.toSubgroup with he | he
    · have h1 := (Subgroup.eq_bot_iff_card _).mp he
      omega
    · have he' : Nat.card Q = Nat.card G := by rw [he, Subgroup.card_top]
      omega
  · have hf := injective_sylow_action_of_simple (by rw [h]; decide : 1 < Nat.card (Sylow 2 G))
    have hd := Subgroup.card_dvd_of_injective _ hf
    rw [Nat.card_perm, h, hG] at hd
    exact ((by decide : ¬ 7296 ∣ Nat.factorial 3) hd).elim
  · exact h

private theorem false_of_order7296_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 7296) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let P : Sylow 19 G := default
  have hP : Nat.card P = 19 ∧ P.index = 384 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 384) hG (by decide)
  have h19 : Nat.card (Sylow 19 G) = 96 :=
    forced_prime_sylow_count hns P hP.1 hP.2 (by decide +kernel)
  let H := normalizer (P : Set G)
  have hH : Nat.card H = 76 := by
    have h := H.card_mul_index
    change Nat.card H * (normalizer (P : Set G)).index = _ at h
    rw [← P.card_eq_index_normalizer, h19, hG] at h
    omega
  let X := Sylow 2 G
  let : Fintype X := Fintype.ofFinite X
  have hdeg := order7296_sylow_two_degrees G hG
  let f := MulAction.toPermHom G X
  have hf : Function.Injective f := injective_sylow_action_of_simple (by rcases hdeg with h | h <;> omega)
  let j : X ↪ Option X := Function.Embedding.some
  let F := (Perm.viaEmbeddingHom j).comp f
  have hF : Function.Injective F := (Perm.viaEmbeddingHom_injective j).comp hf
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 19 (by rw [hP.1])
  have hz' : orderOf (z : G) = 19 := (Subgroup.orderOf_coe z).trans hz
  have hzp : zpowers (z : G) = P.toSubgroup := eq_of_le_of_card_ge
    (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers, hz', hP.1])
  let s := F z
  let C := zpowers s
  let N := normalizer (C : Set (Perm (Option X)))
  have hs : orderOf s = 19 := (orderOf_injective F hF (z : G)).trans hz'
  have hC : Nat.card C = 19 := (Nat.card_zpowers s).trans hs
  have hmap : P.toSubgroup.map F = C :=
    (congrArg (Subgroup.map F) hzp.symm).trans (MonoidHom.map_zpowers F _)
  have hsub : H.map F ≤ N := by
    change H.map F ≤ normalizer (C : Set (Perm (Option X)))
    rw [← hmap]
    exact le_normalizer_map F
  have hdiv : 76 ∣ Nat.card N := by
    simpa only [Subgroup.card_map_of_injective hF, hH] using Subgroup.card_dvd_of_le hsub
  rcases hdeg with hd | hd
  · have hc : Fintype.card (Option X) = 19 + 1 := by
      rw [Fintype.card_option, ← Nat.card_eq_fintype_card, hd]
    exact (by decide : ¬ 76 ∣ 19 * (19 - 1)) (hdiv.trans
      (card_normalizer_prime_perm_succ_dvd (by decide : Nat.Prime 19) hc C hC))
  · have hc : Fintype.card (Option X) = 3 * 19 + 1 := by
      rw [Fintype.card_option, ← Nat.card_eq_fintype_card, hd]
    have hfree (Q : X) : f z Q ≠ Q := by
      intro hx
      have hn := Sylow.smul_eq_iff_mem_normalizer.mp (show (z : G) • Q = Q from hx)
      have hdvd := (normalizer (Q : Set G)).orderOf_dvd_natCard hn
      have hh := (normalizer (Q : Set G)).card_mul_index
      rw [← Q.card_eq_index_normalizer, hd, hG] at hh
      have h128 : Nat.card (normalizer (Q : Set G)) = 128 := by omega
      exact (by decide : ¬ 19 ∣ 128) (hz' ▸ h128 ▸ hdvd)
    have hfix : Function.fixedPoints s = {none} := by
      ext y
      cases y with
      | none =>
        change s none = none ↔ none = none
        exact iff_of_true ((f z).viaEmbedding_apply_of_notMem j none (by
          rintro ⟨y, he⟩; cases he)) rfl
      | some x =>
        change (f z).viaEmbedding j (j x) = j x ↔ some x = none
        rw [Perm.viaEmbedding_apply, j.injective.eq_iff]
        simp [hfree x]
    let u := Perm.sign.comp N.subtype
    have hEven : (H.map F).subgroupOf N ≤ u.ker := by
      intro y hy
      obtain ⟨x, _, he⟩ := (show (y : Perm (Option X)) ∈ H.map F from hy)
      apply MonoidHom.mem_ker.mpr
      change Perm.sign (y : Perm (Option X)) = 1
      rw [← he]
      exact sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) F x
    have hdvd := Subgroup.card_dvd_of_le hEven
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsub).toEquiv,
      Subgroup.card_map_of_injective hF, hH] at hdvd
    have hbad := (Nat.mul_dvd_mul hdvd (dvd_refl 2)).trans
      (repeated_prime_cycles_normalizer s hs (k := 3) (by decide) hc (by rw [hfix]; simp))
    exact (by decide : ¬ 76 * 2 ∣ 19 ^ 3 * Nat.factorial 3 * (19 - 1)) hbad

/-- Every group of order 7296 is solvable. -/
theorem isSolvable_of_order7296 (G : FiniteGrp.{0}) (hG : Nat.card G = 7296) : Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := 7296) ?_ G hG
  intro H hd hs
  let : IsSimpleGroup H := hs
  by_contra hns
  by_cases he : Nat.card H = 7296
  · exact false_of_order7296_simple H he hns
  by_cases he' : Nat.card H = 3648
  · exact hns (isSolvable_of_order3648 H he')
  have htest : ∀ m ∈ SeedThirteen.socleFactoredDivisors 7296, m ≠ 7296 → m ≠ 3648 →
      SeedThirteen.impossibleProper m := by decide +kernel
  have hm := htest _ (SeedThirteen.socleFactoredDivisors_eq 7296 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he he'
  exact SeedThirteen.impossibleProper_sound hm (SeedThirteen.sylowNecessary_of_simple H hns)

/-- There are no nonsolvable isomorphism classes of order 7296. -/
theorem gWith_order7296_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 7296 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 7296 ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hn⟩
    exact hn (isSolvable_of_order7296 G hG)
  simp [gWith, he]

end Erdos1160

/-- info: 'Erdos1160.gWith_order7296_nonsolvable_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order7296_nonsolvable_eq_zero

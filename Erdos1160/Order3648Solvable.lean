module

public import Erdos1160.Order3648InvolutionProducts
import Erdos1160.Order3648Cosets
import all Erdos1160.Order3648Reflection
import all Erdos1160.Order3444Solvable
import all Erdos1160.Order1040InvolutionCentralizers
import Erdos1160.FiniteOddNonsolvableCounts

/-!
# Solvability at order 3648

Products with a fixed inverter cover at most 408 involutions in a
conjugacy class with at least 456 elements.
-/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

private theorem order3648_three_normalizers (G : FiniteGrp.{0}) (hG : Nat.card G = 3648)
    (hn : ¬ Group.IsSolvable G) [Fact (Nat.Prime 3)] [Fact (Nat.Prime 19)]
    (P : Sylow 19 G) (t : G) (ht : orderOf t = 2) (hi : InvertsSubgroup t P.toSubgroup) :
    ∀ Q : Sylow 3 G, Nat.card (normalizer (Q : Set G)) ≤ 48 := by
  let : IsSimpleGroup G := isSimpleGroup_of_order3648_nonsolvable G hG hn
  have h19 (D : Sylow 19 G) := order3648_sylow_nineteen G hG hn D
  have h3 (Q : Sylow 3 G) : Nat.card Q = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 1216) hG (by decide)).1
  have hnot (Q : Sylow 3 G) : ¬ 19 ∣ Nat.card (normalizer (Q : Set G)) :=
    not_dvd_card_normalizer_of_reciprocal Q (h3 Q) (by decide)
      (fun D => (h19 D).1) (fun D => by rw [(h19 D).2.2]; decide)
  let X := Sylow 3 G
  have hfree (Q : X) : Q ∉ fixedPoints P.toSubgroup X := by
    intro hfix
    have hle : P.toSubgroup ≤ normalizer (Q : Set G) := fun x hx =>
      Sylow.smul_eq_iff_mem_normalizer.mp ((mem_fixedPoints.mp hfix) ⟨x, hx⟩)
    exact hnot Q ((h19 P).1 ▸ card_dvd_of_le hle)
  have hbound := card_fixedBy_mul_prime_le_of_inverts P.toSubgroup (h19 P).1 (by decide) hfree hi
  have hmod := simple_fixedBy_mod_four (X := X) (by rw [hG]; decide) (ht ▸ pow_orderOf_eq_one t)
  have hne : Nat.card X ≠ 19 := by
    intro he
    change _ % 4 = _ % 4 at hmod
    rw [he] at hbound hmod
    omega
  intro Q
  let N := normalizer (Q : Set G)
  have hd : Nat.card N ∣ 3648 := hG ▸ N.card_subgroup_dvd_card
  have hcard : Nat.card X = 3648 / Nat.card N :=
    Q.card_eq_index_normalizer.trans (N.index_eq_card_div.trans (by rw [hG]))
  have htest : ∀ k ∈ (3648 : ℕ).divisors, ¬ 19 ∣ k → 3648 / k ≡ 1 [MOD 3] →
      k ≤ 48 ∨ 3648 / k = 19 := by decide +kernel
  have hm : Nat.card X ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  exact (htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (hnot Q) (hcard ▸ hm)).resolve_right
    (fun h => hne (hcard.trans h))

/-- Every group of order 3648 is solvable. -/
theorem isSolvable_of_order3648 (G : FiniteGrp.{0}) (hG : Nat.card G = 3648) : Group.IsSolvable G := by
  classical
  by_contra hn
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let P : Sylow 19 G := default
  obtain ⟨t, ht, hi, _, hF19⟩ := order3648_exists_reflection G hG hn P
  obtain ⟨S, hS, hCS, hsub⟩ := order3648_reflection_stabilizer G hG hn P t ht hi
  let C := centralizer ({t} : Set G)
  have h19 (Q : Sylow 19 G) := (order3648_sylow_nineteen G hG hn Q).2.2
  have hC8 : Nat.card C ≤ 8 := order3648_card_reflection_centralizer_le t P S hS hCS hF19 (h19 P)
  have hN3 := order3648_three_normalizers G hG hn P t ht hi
  have hF3 : Nat.card (fixedBy (Sylow 3 G) t) ≤ 8 := by
    let Q : Sylow 3 G := default
    let N := normalizer (Q : Set G)
    let T := {x : G // IsConj t x ∧ x ∈ N}
    let f (x : T) : N := ⟨x.val, x.property.2⟩
    have hT : Nat.card T ≤ Nat.card N :=
      Nat.card_le_card_of_injective f fun _ _ he => Subtype.ext (congrArg (fun y : N => (y : G)) he)
    have hcount : Nat.card T * Nat.card C = Nat.card (fixedBy (Sylow 3 G) t) * Nat.card N :=
      card_sylow_fixedBy_mul_normalizer t Q
    apply Nat.le_of_mul_le_mul_right (c := Nat.card N) _ Nat.card_pos
    exact (hcount.symm.trans_le (Nat.mul_le_mul hT hC8)).trans_eq (mul_comm _ _)
  have hC3 (R : fixedBy (Sylow 3 G) t) : Nat.card (centralizer (R.val : Set G)) ≤ 24 := by
    let N := normalizer (R.val : Set G)
    let K := centralizer (R.val : Set G)
    have hR : Nat.card R.val = 3 :=
      (sylow_card_index_of_card_eq_prime_pow_mul R.val (a := 1) (k := 1216) hG (by decide)).1
    have htN : t ∈ N := Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp R.property)
    have htK : t ∉ K := by
      intro htK
      have hle : R.val.toSubgroup ≤ C := (sylow_le_involution_centralizer_iff R.val t).mpr htK
      exact (by decide : ¬ 3 ∣ 64) (hR ▸ hS ▸ card_dvd_of_le (hle.trans hCS))
    have hKN : K ≤ N := centralizer_le_normalizer _
    have hlt : Nat.card K < Nat.card N :=
      card_lt_of_lt (lt_of_le_of_ne hKN fun he => htK (he.symm ▸ htN))
    have hc : ∀ n : Fin 49, ∀ k ∈ n.val.divisors, k < n.val → k ≤ 24 := by decide +kernel
    exact hc ⟨Nat.card N, Nat.lt_succ_of_le (hN3 R.val)⟩ _
      (Nat.mem_divisors.mpr ⟨card_dvd_of_le hKN, Nat.card_pos.ne'⟩) hlt
  have hC19 (R : fixedBy (Sylow 19 G) t) : Nat.card (centralizer (R.val : Set G)) ≤ 38 :=
    (Subgroup.card_le_of_le (centralizer_le_normalizer (R.val : Set G))).trans_eq (h19 R.val)
  have hupper := order3648_card_conjugates_le_of_fixed_sylow hG t ht S hS hsub hF19 hF3 hC19 hC3
  have hprod : Nat.card (conjugatesOf t) * Nat.card C = Nat.card G := by
    rw [Nat.mul_comm]
    have h := C.card_mul_index
    change Nat.card C * (centralizer ({t} : Set G)).index = _ at h
    rwa [Subgroup.index_centralizer_eq_ncard, ← Nat.card_coe_set_eq] at h
  have habs := Nat.mul_le_mul hupper hC8
  rw [hprod, hG] at habs
  omega

/-- The nonsolvable subtotal has zero contribution at order 3648. -/
theorem gWith_order3648_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 3648 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 3648 ∧ ¬ Group.IsSolvable G} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro G ⟨hG, hns⟩
    exact hns (isSolvable_of_order3648 G hG)
  simp [gWith, he]

end Erdos1160

module

public import Erdos1160.Classes
public import Erdos1160.TernaryPresentationBudget
public import Mathlib.GroupTheory.Rank
import Erdos1160.CentralExtensionRelators
import Erdos1160.ElementaryTernaryPresentation
import Erdos1160.TernaryRankCentralExtension
import Erdos1160.TernaryRankRecurrence
import Erdos1160.TernaryFrattiniRank

/-!
# Counting ternary groups through presentations of their central quotients

A central Frattini quotient lowers the order without lowering the generator
rank. At each step we retain the generators, add one order relation for the
central kernel, and add one commutation relation per generator.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

private abbrev TernaryPrime := Multiplicative (ZMod 3)

private def HasBoundedRelators (G : Type) [Group G] (d B : ℕ) : Prop :=
  ∃ J : Type, ∃ _ : Finite J, ∃ q : FreeGroup (Fin d) →* G, Function.Surjective q ∧
    ∃ r : J → FreeGroup (Fin d), q.ker = normalClosure (Set.range r) ∧ Nat.card J ≤ B

private theorem card_ternaryPrime : Nat.card TernaryPrime = 3 :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3)

private theorem freeLift_surjective_of_le_frattini {N E Q : Type}
    [Group N] [Group E] [Group Q] [Finite E] {I : Type} (S : GroupExtension N E Q)
    (hF : S.inl.range ≤ frattini E) {q : FreeGroup I →* Q} (hq : Function.Surjective q) :
    Function.Surjective (S.freeLift q) := by
  let e := S.freeLift q
  have hmap : e.range.map S.rightHom = ⊤ := by
    rw [← MonoidHom.range_comp, S.rightHom_comp_freeLift, MonoidHom.range_eq_top.mpr hq]
  have hsup : e.range ⊔ S.rightHom.ker = ⊤ := by
    have h := congrArg (Subgroup.comap S.rightHom) hmap
    rwa [Subgroup.comap_map_eq, Subgroup.comap_top] at h
  apply MonoidHom.range_eq_top.mp
  exact frattini_nongenerating (top_unique
    (hsup ▸ sup_le_sup_left (S.range_inl_eq_ker_rightHom ▸ hF) _))

private theorem rank_le_of_ternary_pow (G : FiniteGrp.{0}) {n : ℕ} (hG : Nat.card G = 3 ^ n) :
    Group.rank G ≤ n := by
  obtain ⟨e⟩ := frattini_ternary_coordinates_rank (IsPGroup.of_card hG)
  have hcard : Nat.card (G ⧸ frattini G) = 3 ^ Group.rank G := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin,
      Nat.card_zmod]
  have hdvd := (frattini G).card_quotient_dvd_card
  rw [hcard, hG] at hdvd
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdvd

private theorem exists_boundedRelators_ternary_pow {d k : ℕ} (G : FiniteGrp.{0})
    (hG : Nat.card G = 3 ^ (d + k)) (hrank : Group.rank G = d) :
    HasBoundedRelators G d ((d + 1).choose 2 + (d + 1) * k) := by
  induction k generalizing G with
  | zero =>
    obtain ⟨e⟩ := mulEquiv_ternary_coordinates_of_card_eq_rank (show Nat.card G = 3 ^ d from hG) hrank
    obtain ⟨q, r, hq, hr⟩ := exists_ternary_coordinate_presentation d
    refine ⟨ElementaryTernaryRelator d, inferInstance, e.symm.toMonoidHom.comp q,
      e.symm.surjective.comp hq, r, ?_, ?_⟩
    · exact (MonoidHom.ker_comp_of_injective q e.symm.toMonoidHom e.symm.injective).trans hr
    · rw [card_elementaryTernaryRelator, mul_zero, add_zero]
  | succ k ih =>
    obtain ⟨Q, hQ, hd, S, hcomm, hF⟩ :=
      exists_ternary_central_extension_frattini_same_rank G hG (by omega : Group.rank G ≤ d + k)
    obtain ⟨J, hJ, q, hq, r, hr, hcard⟩ := ih Q hQ (hd.trans hrank)
    let : Finite J := hJ
    let e := S.freeLift q
    have he : Function.Surjective e := freeLift_surjective_of_le_frattini S hF hq
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_prime_card card_ternaryPrime)
    have hπ : S.rightHom.ker = zpowers (S.inl a) := by
      rw [← MonoidHom.map_zpowers, ha, Subgroup.map_top, S.range_inl_eq_ker_rightHom]
    have hcenter : S.inl a ∈ center G :=
      Subgroup.mem_center_iff.mpr fun g => (hcomm a g).symm
    have hcomp : (S.rightHom.comp e).ker = normalClosure (Set.range r) := by
      rw [S.rightHom_comp_freeLift]
      exact hr
    obtain ⟨r', hr'⟩ := exists_central_extension_relators e he S.rightHom hcenter hπ r hcomp
    refine ⟨J ⊕ (Fin d ⊕ Unit), inferInstance, e, he, r', hr', ?_⟩
    simp only [Nat.card_sum, Nat.card_fin, show Nat.card Unit = 1 from Nat.card_unique, Nat.mul_succ]
    omega

/-- A fixed ternary generator rank bounds the count by multiplying the
central extension budgets along a rank-preserving chain. -/
theorem gWith_ternary_pow_of_fixed_rank (d k : ℕ) :
    gWith (fun G => Group.rank G = d) (3 ^ (d + k)) ≤
      3 ^ (k * (d + 1).choose 2 + (d + 1) * k.choose 2) := by
  induction k with
  | zero =>
    simpa using gWith_ternary_pow_rank_eq_self_le_one d
  | succ k ih =>
    have h := gWith_ternary_pow_rank_eq_succ_le (n := d + k) (d := d)
      (A := 3 ^ ((d + 1).choose 2 + (d + 1) * k)) (by omega) (fun Q hQ hd => by
        obtain ⟨J, hJ, q, hq, r, hr, hcard⟩ := exists_boundedRelators_ternary_pow Q hQ hd
        let : Finite J := hJ
        have hb := gWith_central_presentation_le TernaryPrime Q (3 ^ (d + k + 1)) q hq r hr
        rw [card_ternaryPrime] at hb
        exact hb.trans (Nat.pow_le_pow_right (by decide) hcard))
    exact h.trans (calc
      _ ≤ 3 ^ (k * (d + 1).choose 2 + (d + 1) * k.choose 2) *
          3 ^ ((d + 1).choose 2 + (d + 1) * k) := Nat.mul_le_mul_right _ ih
      _ = 3 ^ ((k + 1) * (d + 1).choose 2 + (d + 1) * (k + 1).choose 2) := by
        rw [← pow_add]
        apply congrArg (fun a : ℕ => (3 : ℕ) ^ a)
        have hchoose : (k + 1).choose 2 = k + k.choose 2 := by
          simpa only [Nat.choose_one_right] using Nat.choose_succ_succ k 1
        rw [hchoose, Nat.succ_mul k, Nat.mul_add]
        omega)

/-- Sum the presentation bounds over all possible generator ranks. -/
theorem g_three_pow_le_rank_sum (n : ℕ) :
    g (3 ^ n) ≤ ∑ d ∈ range (n + 1),
      3 ^ ((n - d) * (d + 1).choose 2 + (d + 1) * (n - d).choose 2) := by
  classical
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 3 ^ n}
  let Y (d : Fin (n + 1)) := classesWith (fun G => Group.rank G = d.val) (3 ^ n)
  have hcover (x : X) : ∃ d, x.val ∈ Y d := by
    obtain ⟨G, hG, hc⟩ := x.property
    refine ⟨⟨Group.rank G, Nat.lt_succ_of_le (rank_le_of_ternary_pow G hG)⟩, G, ⟨hG, rfl⟩, hc⟩
  let f (x : X) : Σ d : Fin (n + 1), Y d := ⟨(hcover x).choose, x.val, (hcover x).choose_spec⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun a : Σ d : Fin (n + 1), Y d => a.2.val) h
  let : ∀ d, Finite (Y d) := fun _ => classesWith_finite _ _
  calc
    _ = Nat.card X := (Nat.card_coe_set_eq X).symm
    _ ≤ Nat.card (Σ d : Fin (n + 1), Y d) := Nat.card_le_card_of_injective f hf
    _ = ∑ d : Fin (n + 1), Nat.card (Y d) := Nat.card_sigma
    _ ≤ ∑ d : Fin (n + 1), 3 ^ ((n - d.val) * (d.val + 1).choose 2 + (d.val + 1) * (n - d.val).choose 2) := by
      apply Finset.sum_le_sum
      intro d _
      have h := gWith_ternary_pow_of_fixed_rank d.val (n - d.val)
      rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ d.isLt)] at h
    _ = _ := Fin.sum_univ_eq_sum_range
      (fun d : ℕ => 3 ^ ((n - d) * (d + 1).choose 2 + (d + 1) * (n - d).choose 2)) (n + 1)

/-- All thirteen exceptional ternary powers satisfy the first finite
odd-order count budget. -/
theorem ternaryPowerCountRemainder_proved : TernaryPowerCountRemainder :=
  ternaryPowerCountRemainder_of_presentation_bounds (fun e _ => g_three_pow_le_rank_sum e)

end Erdos1160

/-- info: 'Erdos1160.g_three_pow_le_rank_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_pow_le_rank_sum

/-- info: 'Erdos1160.ternaryPowerCountRemainder_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ternaryPowerCountRemainder_proved

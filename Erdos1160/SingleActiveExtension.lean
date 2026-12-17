module

public import Erdos1160.ElementaryExtensionChartCount
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

@[expose] public section

open CategoryTheory GroupExtension Finset
open scoped BigOperators

namespace Erdos1160

/-- A lift that acts trivially on the kernel commutes with all kernel elements. -/
private theorem commute_inl_of_trivial_lift {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (y : E) (hy : S.conjAct y = 1) (a : N) :
    Commute y (S.inl a) := by
  have h := S.inl_conjAct_comm (e := y) (n := a)
  rw [hy, MulAut.one_apply] at h
  exact (eq_mul_inv_iff_mul_eq.mp h).symm

/-- In an abelian quotient, conjugation of a lift differs from that lift
by an element of the kernel. -/
private theorem conjugate_lift_coordinate {N E Q : Type*} [Group N] [Group E] [CommGroup Q]
    (S : GroupExtension N E Q) (x y : E) :
    ∃ a : N, x * y * x⁻¹ = S.inl a * y := by
  have hk : x * y * x⁻¹ * y⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (x * y * x⁻¹ * y⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom x) (S.rightHom y)]
    group
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

/-- A swap value between two passive lifts is fixed by conjugation by any lift. -/
theorem fixed_swap_of_passive_lifts {N E Q : Type*} [CommGroup N] [Group E] [CommGroup Q]
    (S : GroupExtension N E Q) (x y z : E) (hy : S.conjAct y = 1) (hz : S.conjAct z = 1)
    (b : N) (hb : z * y = S.inl b * (y * z)) : S.conjAct x b = b := by
  obtain ⟨u, hu⟩ := conjugate_lift_coordinate S x y
  obtain ⟨v, hv⟩ := conjugate_lift_coordinate S x z
  have hu' : MulAut.conj x y = S.inl u * y := hu
  have hv' : MulAut.conj x z = S.inl v * z := hv
  have hinl : MulAut.conj x (S.inl b) = S.inl (S.conjAct x b) :=
    (S.inl_conjAct_comm (e := x) (n := b)).symm
  have hmove (w t : E) (a c : N) (hw : S.conjAct w = 1) :
      (S.inl a * w) * (S.inl c * t) = S.inl (a * c) * (w * t) := by
    calc
      _ = S.inl a * (w * S.inl c) * t := by group
      _ = S.inl a * (S.inl c * w) * t := by rw [(commute_inl_of_trivial_lift S w hw c).eq]
      _ = _ := by rw [map_mul]; group
  have h := congrArg (fun a : E => MulAut.conj x a) hb
  simp only [map_mul, hu', hv', hinl] at h
  rw [hmove z y v u hz, hmove y z u v hy, hb,
    ← mul_assoc (S.inl (v * u)), ← map_mul, ← mul_assoc (S.inl (S.conjAct x b)), ← map_mul] at h
  have hc := S.inl_injective (mul_right_cancel h)
  rw [mul_comm (S.conjAct x b) (u * v), mul_comm v u] at hc
  exact (mul_left_cancel hc).symm

/-- The square of an active lift is fixed by its action on the kernel. -/
theorem fixed_square_of_active_lift {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (x : E) (a : N) (ha : x ^ 2 = S.inl a) :
    S.conjAct x a = a := by
  apply S.inl_injective
  rw [S.inl_conjAct_comm, ← ha]
  group

/-- The fixed subgroup of a nonidentity automorphism of a group of order four
has at most two elements. -/
theorem card_fixed_automorphism_order_four_le {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 4) (α : MulAut N) (hα : α ≠ 1) :
    Nat.card {z : N // α z = z} ≤ 2 := by
  let H := α.toMonoidHom.eqLocus (MonoidHom.id N)
  have hd : Nat.card H ∣ 2 ^ 2 := by
    rw [show 2 ^ 2 = 4 by decide, ← hN]
    exact H.card_subgroup_dvd_card
  obtain ⟨j, hj, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  change Nat.card H ≤ 2
  rw [hc]
  interval_cases j
  · decide
  · decide
  · exfalso
    have ht : H = ⊤ := Subgroup.eq_top_of_card_eq H (hc.trans hN.symm)
    apply hα
    ext z
    exact (show z ∈ H from ht ▸ Subgroup.mem_top z)

/-- The automorphism data leave at most forty binary choices in a seven-generator
extension chart over a kernel of order four with only the first lift active. -/
theorem gWith_single_active_seven_lifts_le {N Q : Type} [CommGroup N] [CommGroup Q] [Finite N]
    (P : FiniteGrp.{0} → Prop) (n : ℕ) (hN : Nat.card N = 4) (α : MulAut N) (hα : α ≠ 1)
    (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 7 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1) :
    gWith P n ≤ 2 ^ 40 := by
  let Fixed : Set N := {z | α z = z}
  let A (i : Fin 7) : Set N := if i = 0 then Fixed else Set.univ
  let B (p : ElementarySwapPosition (Fin 7)) : Set N := if p.val.1 = 0 then Set.univ else Fixed
  let action (i : Fin 7) : MulAut N := if i = 0 then α else 1
  have hchart := gWith_elementary_extension_chart_le P n action A B (by
    intro E hE hPE
    obtain ⟨S, x, hbij, hactive, hpassive⟩ := hP E hE hPE
    refine ⟨S, x, hbij, fun i => ?_, fun i => ?_, fun p => ?_⟩
    · by_cases hi : i = 0
      · simpa [action, hi] using hactive
      · simpa [action, hi] using hpassive i hi
    · have hk : x i ^ 2 ∈ S.rightHom.ker := by
        change S.rightHom (x i ^ 2) = 1
        rw [map_pow, hQ]
      obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
      by_cases hi : i = 0
      · subst i
        have ha' := fixed_square_of_active_lift S (x 0) a ha.symm
        rw [hactive] at ha'
        exact ⟨⟨a, by simp [A, Fixed, ha']⟩, ha.symm⟩
      · exact ⟨⟨a, by simp [A, hi]⟩, ha.symm⟩
    · let y := x p.val.1
      let z := x p.val.2
      have hk : z * y * (y * z)⁻¹ ∈ S.rightHom.ker := by
        change S.rightHom (z * y * (y * z)⁻¹) = 1
        simp only [map_mul, map_inv]
        rw [mul_comm (S.rightHom z) (S.rightHom y), mul_inv_cancel]
      obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
      have hb' : z * y = S.inl b * (y * z) := by
        rw [hb, inv_mul_cancel_right]
      by_cases hi : p.val.1 = 0
      · exact ⟨⟨b, by simp [B, hi]⟩, hb'⟩
      · have hj : p.val.2 ≠ 0 :=
          ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
        have hfix := fixed_swap_of_passive_lifts S (x 0) y z (hpassive _ hi) (hpassive _ hj) b hb'
        rw [hactive] at hfix
        exact ⟨⟨b, by simp [B, Fixed, hi, hfix]⟩, hb'⟩)
  let aBudget (i : Fin 7) : ℕ := if i = 0 then 2 else 4
  let bBudget (p : ElementarySwapPosition (Fin 7)) : ℕ := if p.val.1 = 0 then 4 else 2
  have hfixed : Nat.card Fixed ≤ 2 := card_fixed_automorphism_order_four_le hN α hα
  have hA (i : Fin 7) : Nat.card (A i) ≤ aBudget i := by
    by_cases hi : i = 0
    · simpa only [A, aBudget, ite_eq_left hi] using hfixed
    · simp [A, aBudget, hi, hN]
  have hB (p : ElementarySwapPosition (Fin 7)) : Nat.card (B p) ≤ bBudget p := by
    by_cases hp : p.val.1 = 0
    · simp [B, bBudget, hp, hN]
    · simpa only [B, bBudget, ite_eq_right hp] using hfixed
  exact hchart.trans ((Nat.mul_le_mul
    (prod_le_prod fun i _ => hA i) (prod_le_prod fun p _ => hB p)).trans (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.fixed_swap_of_passive_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.fixed_swap_of_passive_lifts

/-- info: 'Erdos1160.gWith_single_active_seven_lifts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_single_active_seven_lifts_le

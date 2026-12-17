module

public import Erdos1160.BoundedOrbitCosets
public import Erdos1160.WeightedCosetCount
import Erdos1160.IndexPrimeSubgroupMark
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard

/-! # Orbit multiplicities for groups of order twenty-five -/

@[expose] public section

open Equiv Subgroup MulAction Finset

namespace Erdos1160.OrderTwentyFiveActions

variable (A : Type) [Group A] [Finite A]

abbrev Lines := {H : Subgroup A // H.index = 5}

noncomputable def row : Fin (Nat.card (Lines A) + 2) → Subgroup A :=
  Fin.cons ⊤ (Fin.cons ⊥ (fun i => ((Finite.equivFin (Lines A)).symm i).val))

abbrev Inventory (d : ℕ) := {v : Fin (Nat.card (Lines A) + 2) → Fin (d + 1) //
  Nat.card (BoundedOrbitSpace (row A) v) = d}

noncomputable abbrev model {d : ℕ} (v : Inventory A d) :=
  WeightedCosets.actionRange A (BoundedOrbitSpace (row A) v.val) d

theorem exists_action (hA : Nat.card A = 25) {X : Type} [Finite X] [MulAction A X]
    {d : ℕ} (hX : Nat.card X = d) :
    ∃ (v : Inventory A d) (e : BoundedOrbitSpace (row A) v.val ≃ X),
      ∀ (a : A) x, e (a • x) = a • e x := by
  classical
  have pick (K : Subgroup A) : ∃ i, row A i = K := by
    have hdiv : K.index ∣ 25 := hA ▸ K.index_dvd_card
    have hh : ∀ k ∈ (25 : ℕ).divisors, k = 1 ∨ k = 5 ∨ k = 25 := by decide
    rcases hh _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) with h | h | h
    · exact ⟨0, K.index_eq_one.mp h |>.symm⟩
    · let j := Finite.equivFin (Lines A) ⟨K, h⟩
      exact ⟨j.succ.succ, congrArg Subtype.val ((Finite.equivFin (Lines A)).symm_apply_apply _)⟩
    · have hc := K.card_mul_index
      rw [h, hA] at hc
      exact ⟨(0 : Fin (Nat.card (Lines A)+1)).succ, (K.eq_bot_of_card_eq (by omega)).symm⟩
  have hb : Nat.card (orbitRel.Quotient A X) ≤ d :=
    (Nat.card_le_card_of_surjective (Quotient.mk'' : X → orbitRel.Quotient A X)
      Quotient.mk''_surjective).trans_eq hX
  obtain ⟨v,e,he⟩ := exists_bounded_orbit_cosets (row A) hb (fun o => by
    obtain ⟨i,hi⟩ := pick (stabilizer A o.out)
    exact ⟨i,o.out,Quotient.out_eq' o,hi⟩)
  exact ⟨⟨v,(Nat.card_congr e).trans hX⟩,e,he⟩

theorem exists_model {G : Type} [Group G] (H : Subgroup G) (hH : Nat.card H = 25)
    (m : A ≃* H) {d : ℕ} (ρ : G →* Perm (Fin d)) (hρ : Function.Injective ρ) :
    ∃ (v : Inventory A d) (F : G →* Perm (Fin d)),
      Function.Injective F ∧ H.map F = model A v := by
  let X := Fin d
  let φ := ρ.comp (H.subtype.comp m.toMonoidHom)
  let _ : MulAction A X := MulAction.compHom X φ
  obtain ⟨v,e,he⟩ := exists_action A ((Nat.card_congr m.toEquiv).trans hH) (Nat.card_fin d)
  exact ⟨v, WeightedCosets.transport_range H m d (Nat.card_fin _) ρ hρ e he⟩

private theorem degree (hA : Nat.card A = 25) {d : ℕ} (v : Inventory A d) :
    (v.val 0).val + 25 * (v.val (Fin.succ 0)).val +
      5 * ∑ i : Fin (Nat.card (Lines A)), (v.val i.succ.succ).val = d := by
  have h := v.property
  rw [Nat.card_sigma, Fintype.sum_sigma] at h
  simp only [← index_eq_card, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  simp only [row, Fin.cons_zero, Fin.cons_succ, index_top, index_bot, hA, mul_one] at h
  simp_rw [((Finite.equivFin (Lines A)).symm _).property] at h
  simp only [Nat.cast_id] at h
  rw [← Finset.sum_mul] at h
  omega

theorem card_inventory_le (hA : Nat.card A = 25) (d : ℕ) :
    Nat.card (Inventory A d) ≤ (d / 25 + 1) * (6 + d / 5).choose 6 := by
  classical
  let k := Nat.card (Lines A)
  have hk : k ≤ 6 := card_index_prime_subgroups_le (p := 5) (a := 2) Nat.prime_five hA (by decide +kernel)
  let line (v : Inventory A d) (i : Fin k) := (v.val i.succ.succ).val
  let mass (v : Inventory A d) := ∑ i, line v i
  have eqn (v : Inventory A d) :
      (v.val 0).val + 25*(v.val (Fin.succ 0)).val + 5*mass v = d := degree A hA v
  let total (v : Inventory A d) : {f : Fin (k+1) → ℕ // ∑ i, f i = d/5} :=
    ⟨Fin.cons (d/5 - mass v) (line v), by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change d/5 - mass v + mass v = d/5
      have := eqn v
      omega⟩
  let E := Sym.equivNatSumOfFintype (Fin (k+1)) (d/5)
  let enc (v : Inventory A d) : Fin (d/25+1) × Sym (Fin (k+1)) (d/5) :=
    (⟨(v.val (Fin.succ 0)).val, by have := eqn v; omega⟩, E.symm (total v))
  have hi : Function.Injective enc := by
    intro v w he
    have hr : (v.val (Fin.succ 0)).val = (w.val (Fin.succ 0)).val := congrArg (fun t => t.1.val) he
    have hl : total v = total w := E.symm.injective (congrArg Prod.snd he)
    have hline (i : Fin k) : line v i = line w i := congrArg (fun f => f.val i.succ) hl
    have hm : mass v = mass w := sum_congr rfl (fun i _ => hline i)
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.ext (hline z)) j) i
    · apply Fin.ext
      have := eqn v
      have := eqn w
      omega
    · exact Fin.ext hr
  calc
    _ ≤ _ := Nat.card_le_card_of_injective enc hi
    _ = (d/25+1) * (k+d/5).choose (d/5) := by
      rw [Nat.card_prod, Nat.card_fin, Sym.natCard_sym_eq_choose, Nat.card_fin,
        show k+1+d/5-1 = k+d/5 by omega]
    _ ≤ (d/25+1) * (6+d/5).choose (d/5) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    _ = _ := by rw [← Nat.choose_symm_add]

end Erdos1160.OrderTwentyFiveActions

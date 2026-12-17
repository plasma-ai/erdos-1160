module

public import Erdos1160.FiniteFieldProjectiveCatalogue
public import Erdos1160.NonsolvableGeneratorRank

import Erdos1160.ChiefFactorLogBound
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.SmallValues

/-!
# Projective terminal catalogues at the chief-factor envelope
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The generator saved in a nontrivial radical-free group pays for a
quadratic number of targets, each of order at most the source order squared. -/
theorem gWith_radical_free_le_envelope_of_quadratic_catalogue
    (P : FiniteGrp.{0} → Prop) {d : ℕ} (hd : 0 < d) {I : Type} [Fintype I]
    (A : I → FiniteGrp.{0}) (hc : Fintype.card I ≤ d ^ 2)
    (hA : ∀ i, Nat.card (A i) ≤ d ^ 2)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = d → P G →
      ∃ i, ∃ f : G →* A i, Function.Injective f) :
    gWith (fun E => solvableRadical E = ⊥ ∧ P E) d ≤ chiefFactorEnvelope d := by
  classical
  by_cases h1 : d = 1
  · subst d
    have h : gWith (fun E => solvableRadical E = ⊥ ∧ P E) 1 ≤ g 1 :=
      Set.ncard_le_ncard (Set.image_mono fun _ hg => hg.1) (classes_finite 1)
    rw [g_one] at h
    exact h.trans (chiefFactorEnvelope_pos (by decide : 0 < 1))
  let t := d.primeFactorsList.length - 1
  have hpos := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil d).mpr (by omega))
  have ht : t + 1 = d.primeFactorsList.length := by dsimp [t]; omega
  let Q (i : I) (G : FiniteGrp.{0}) := (∃ f : G →* A i, Function.Injective f) ∧ Group.rank G ≤ t
  have hsum : gWith (fun E => solvableRadical E = ⊥ ∧ P E) d ≤ ∑ i, gWith (Q i) d := by
    apply Higman.gWith_le_sum_of_order_cover
    intro G hG h
    obtain ⟨i, fi⟩ := hcover G hG h.2
    let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hG.symm ▸ (by omega : 1 < d))
    have hns : ¬ Group.IsSolvable G := by
      intro hs
      let : Group.IsSolvable G := hs
      have H := le_solvableRadical (⊤ : Subgroup G)
      rw [h.1] at H
      exact bot_ne_top (top_le_iff.mp H)
    have hr := rank_add_one_le_primeFactorsList_length_of_nonsolvable G hns
    rw [hG] at hr
    exact ⟨i, fi, by omega⟩
  have hw : 0 < chiefFactorWeight d := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  calc
    _ ≤ ∑ i, gWith (Q i) d := hsum
    _ ≤ ∑ _ : I, (d ^ 2) ^ t := sum_le_sum fun i _ =>
      (gWith_of_embeds_rank_le (A i) d t).trans (Nat.pow_le_pow_left (hA i) _)
    _ = Fintype.card I * (d ^ 2) ^ t := by simp
    _ ≤ d ^ 2 * (d ^ 2) ^ t := Nat.mul_le_mul_right _ hc
    _ = d ^ (2 * d.primeFactorsList.length) := by rw [← pow_succ', ht, ← pow_mul]
    _ ≤ chiefFactorEnvelope d := by
      unfold chiefFactorEnvelope
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d ^ (2 * d.primeFactorsList.length)) hw

theorem gWith_radical_free_small_field_projective_le_chiefFactorEnvelope (d : ℕ) (hd : 0 < d) :
    gWith (fun E => solvableRadical E = ⊥ ∧ HasSmallFieldProjectiveRepresentation E) d ≤
      chiefFactorEnvelope d := by
  classical
  let I := {i : Fin d × Fin d // Nat.card (fieldProjectiveTarget i.1.val i.2.val) ≤ d ^ 2}
  let A (i : I) := fieldProjectiveTarget i.val.1.val i.val.2.val
  apply gWith_radical_free_le_envelope_of_quadratic_catalogue _ hd A
    ((Fintype.card_le_of_injective (Subtype.val : I → Fin d × Fin d) Subtype.val_injective).trans_eq
      (by simp [pow_two])) (fun i => i.property)
  rintro G hG ⟨q, r, _, hq, hr, hT, f, hf⟩
  exact ⟨⟨(⟨q, by omega⟩, ⟨r, hG ▸ hr⟩), hG ▸ hT⟩, f, hf⟩

theorem gWith_radical_free_small_residue_projective_le_chiefFactorEnvelope (d : ℕ) (hd : 0 < d) :
    gWith (fun E => solvableRadical E = ⊥ ∧ HasSmallProjectiveRepresentation E) d ≤
      chiefFactorEnvelope d := by
  classical
  let I := {i : Fin d × Fin d // Nat.card (residueProjectiveTarget i.1.val i.2.val) ≤ d ^ 2}
  let A (i : I) := residueProjectiveTarget i.val.1.val i.val.2.val
  apply gWith_radical_free_le_envelope_of_quadratic_catalogue _ hd A
    ((Fintype.card_le_of_injective (Subtype.val : I → Fin d × Fin d) Subtype.val_injective).trans_eq
      (by simp [pow_two])) (fun i => i.property)
  rintro G hG ⟨q, r, hq, hr, hT, f, hf⟩
  exact ⟨⟨(⟨q, hG ▸ hq⟩, ⟨r, hG ▸ hr⟩), hG ▸ hT⟩, f, hf⟩

end Erdos1160

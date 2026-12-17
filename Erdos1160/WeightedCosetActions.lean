module

public import Erdos1160.WeightedCosetWords
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Finite actions represented by ordered lists of point stabilizers -/

@[expose] public section

open Equiv MulAction Subgroup
namespace Erdos1160.WeightedCosets

variable {A : Type} [Group A] [Finite A] {I : ℕ → Type}

abbrev Space (row : (i : (j : ℕ) × I j) → Subgroup A) (l : List ((j : ℕ) × I j)) :=
  (k : Fin l.length) × (A ⧸ row (l.get k))

theorem action_models (row : (i : (j : ℕ) × I j) → Subgroup A)
    {Y : Type} [Finite Y] [MulAction A Y] {scale n : ℕ} (hp : 0 < scale) (hY : Nat.card Y = scale*n)
    (pick : ∀ x : Y, ∃ (i : (j : ℕ) × I j) (g : A), row i = stabilizer A (g • x) ∧
      (row i).index = scale*(i.1+1)) :
    ∃ (w : Word I n) (e : Space row (decode n w) ≃ Y),
      ∀ (a : A) x, e (a • x) = a • e x := by
  classical
  let Ω := orbitRel.Quotient A Y
  let _ := Fintype.ofFinite Ω
  let enum := (Finite.equivFin Ω).symm
  choose tag mover hrow hdeg using fun (o : Ω) => pick o.out
  let pt (o : Ω) := mover o • o.out
  have hpt : Function.LeftInverse Quotient.mk'' pt := by
    intro o
    apply Eq.trans _ (Quotient.out_eq' o)
    exact Quotient.sound' ⟨mover o,rfl⟩
  let l := List.ofFn (fun i => tag (enum i))
  have hc : Nat.card Y = ∑ o : Ω, (row (tag o)).index := by
    rw [Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer' A Y hpt), Nat.card_sigma]
    exact Finset.sum_congr rfl (fun o _ => by rw [hrow]; exact (index_eq_card _).symm)
  have hw : weights l = n := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← hY, hc]
    unfold weights
    rw [show l = _ from rfl,List.map_ofFn,List.sum_ofFn, Finset.mul_sum]
    calc
      _ = ∑ i : Fin (Nat.card Ω), (row (tag (enum i))).index :=
        Finset.sum_congr rfl (fun i _ => (hdeg _).symm)
      _ = _ := enum.sum_comp (fun o => (row (tag o)).index)
  obtain ⟨w, hd⟩ := realize l
  have he : ∃ (e : Space row l ≃ Y), ∀ (a : A) x, e (a • x) = a • e x := by
    let f : Fin l.length ≃ Ω := (finCongr List.length_ofFn).trans enum
    have hs (i : Fin l.length) : row (l.get i) = stabilizer A (pt (f i)) := by
      simp only [l, List.get_ofFn]; exact hrow _
    let eqv (H K : Subgroup A) (h : H = K) : (A ⧸ H) ≃ (A ⧸ K) := h ▸ Equiv.refl _
    have comm (H K : Subgroup A) (h : H = K) (a : A) (q : A ⧸ H) :
        eqv H K h (a • q) = a • eqv H K h q := by subst K; rfl
    let e := (Equiv.sigmaCongr f (fun i => eqv _ _ (hs i))).trans
      (selfEquivSigmaOrbitsQuotientStabilizer' A Y hpt).symm
    refine ⟨e,fun a ⟨i,q⟩ => ?_⟩
    change ofQuotientStabilizer A (pt (f i)) (eqv _ _ (hs i) (a • q)) =
      a • ofQuotientStabilizer A (pt (f i)) (eqv _ _ (hs i) q)
    rw [comm,ofQuotientStabilizer_smul]
  subst n
  refine ⟨w, ?_⟩
  rw [hd]; exact he

end Erdos1160.WeightedCosets

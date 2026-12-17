module

public import Erdos1160.Order7920Cosets
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order7920

variable {A : Type*} [Group A] [Finite A]

omit [Finite A] in
theorem card_fixed_equiv {X Y : Type*} [MulAction A X] [MulAction A Y]
    (e : X ≃ Y) (he : ∀ (a : A) (x : X), e (a • x) = a • e x) (U : Subgroup A) :
    Nat.card (fixedPoints U X) = Nat.card (fixedPoints U Y) := by
  apply Nat.card_congr (e.subtypeEquiv _)
  intro x
  constructor
  · intro hx
    exact mem_fixedPoints.mpr (fun u => (he u x).symm.trans (congrArg e (mem_fixedPoints.mp hx u)))
  · intro hy
    exact mem_fixedPoints.mpr (fun u => e.injective ((he u x).trans (mem_fixedPoints.mp hy u)))

omit [Finite A] in
private theorem fixed_top (U : Subgroup A) : Nat.card (fixedPoints U (A ⧸ (⊤ : Subgroup A))) = 1 := by
  let : Subsingleton (A ⧸ (⊤ : Subgroup A)) := Finite.card_le_one_iff_subsingleton.mp (by rw [← Subgroup.index_eq_card,index_top])
  have he : fixedPoints U (A ⧸ (⊤ : Subgroup A)) = Set.univ := Set.eq_univ_of_forall fun _ =>
    mem_fixedPoints.mpr fun _ => Subsingleton.elim _ _
  rw [he,Nat.card_congr (Equiv.Set.univ _),← Subgroup.index_eq_card,index_top]

private theorem fixed_empty (U H : Subgroup A) (hh : Nat.card H < Nat.card U) :
    Nat.card (fixedPoints U (A ⧸ H)) = 0 := by
  have he : fixedPoints U (A ⧸ H) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    let o : A ⧸ H := (1 : A)
    obtain ⟨a,ha⟩ := exists_smul_eq A o x
    have hcard := Nat.card_congr (stabilizerEquivStabilizer ha.symm).toEquiv
    change Nat.card (stabilizer A ((1 : A) : A ⧸ H)) = _ at hcard
    rw [stabilizer_quotient] at hcard
    have hle : U ≤ stabilizer A x := fun u hu => mem_fixedPoints.mp hx ⟨u,hu⟩
    exact hh.not_ge ((card_le_of_le hle).trans_eq hcard.symm)
  rw [he]
  simp

private theorem fixed_self (Q : Sylow 5 A) (hn : normalizer (Q : Set A) = Q.toSubgroup) :
    Nat.card (fixedPoints Q (A ⧸ Q.toSubgroup)) = 1 := by
  let H := Q.toSubgroup
  let o : A ⧸ H := (1 : A)
  have hs : stabilizer A o = H := stabilizer_quotient H
  have he : fixedPoints Q (A ⧸ H) = {o} := by
    ext x
    constructor
    · intro hx
      obtain ⟨g,hg⟩ := exists_smul_eq A o x
      have hle : H ≤ stabilizer A x := fun q hq => mem_fixedPoints.mp hx ⟨q,hq⟩
      rw [← hg,stabilizer_smul_eq_stabilizer_map_conj,hs] at hle
      have hmap := eq_of_le_of_card_ge hle (card_map_of_injective (K := H) (MulAut.conj g).injective).le
      have hgn : g ∈ normalizer (H : Set A) := mem_normalizer_iff_map_conj_eq.mpr hmap.symm
      have hgh : g ∈ H := by change g ∈ Q.toSubgroup; rw [← hn]; exact hgn
      have hgo : g ∈ stabilizer A o := hs.symm ▸ hgh
      exact hg.symm.trans (mem_stabilizer_iff.mp hgo)
    · rintro rfl
      exact mem_fixedPoints.mpr fun q => (show (q : A) • o = o from mem_stabilizer_iff.mp (hs.symm ▸ q.property : (q : A) ∈ stabilizer A o))
  rw [he]
  simp

theorem card_fixed_space (Q : Sylow 5 A) (v : Fin 3 → ℕ) (U : Subgroup A) :
    Nat.card (fixedPoints U (Space Q v)) =
      ∑ i, v i * Nat.card (fixedPoints U (A ⧸ row Q i)) := by
  classical
  let J := Σ i : Fin 3, Fin (v i)
  let e : fixedPoints U (Space Q v) ≃ (Σ j : J, fixedPoints U (A ⧸ row Q j.1)) :=
    { toFun x := ⟨x.val.1,x.val.2,mem_fixedPoints.mpr fun u =>
          (Sigma.mk.inj (mem_fixedPoints.mp x.property u)).2.eq⟩
      invFun y := ⟨⟨y.1,y.2.val⟩,mem_fixedPoints.mpr fun u =>
          congrArg (Sigma.mk y.1) (mem_fixedPoints.mp y.2.property u)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e,Nat.card_sigma,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ _j : Fin (v i), Nat.card (fixedPoints U (A ⧸ row Q i))) = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

theorem profile_numbers (Q : Sylow 5 A) (ha : Nat.card A = 55) (hq : Nat.card Q = 5)
    (hn : normalizer (Q : Set A) = Q.toSubgroup) (v : Fin 3 → ℕ)
    (hd : Nat.card (Space Q v) = 144)
    (h1 : Nat.card (fixedPoints (⊤ : Subgroup A) (Space Q v)) = 1)
    (hF : Nat.card (fixedPoints Q (Space Q v)) ∣ 120) :
    (∀ i, v i = ![1,3,2] i) ∧ Nat.card (fixedPoints Q (Space Q v)) = 4 := by
  have hidx : Q.index = 11 := by rw [Q.toSubgroup.index_eq_card_div,hq,ha]
  have hcard : v 0 + 11 * v 1 + 55 * v 2 = 144 := by
    rw [show Nat.card (Space Q v) = ∑ i : Fin 3, v i * (row Q i).index by
      change Nat.card (Σ j : Σ i : Fin 3, Fin (v i), A ⧸ row Q j.1) = _
      rw [Nat.card_sigma,Fintype.sum_sigma]; simp [Subgroup.index_eq_card]] at hd
    simpa [Fin.sum_univ_three,row,hidx,ha,Nat.mul_comm] using hd
  have hu : v 0 = 1 := by
    rw [card_fixed_space,Fin.sum_univ_three] at h1
    change v 0 * Nat.card (fixedPoints (⊤ : Subgroup A) (A ⧸ (⊤ : Subgroup A))) +
      v 1 * Nat.card (fixedPoints (⊤ : Subgroup A) (A ⧸ Q.toSubgroup)) +
      v 2 * Nat.card (fixedPoints (⊤ : Subgroup A) (A ⧸ (⊥ : Subgroup A))) = 1 at h1
    rwa [fixed_top,fixed_empty _ Q.toSubgroup (by rw [card_top,ha,hq]; decide),
      fixed_empty _ ⊥ (by rw [card_bot,card_top,ha]; decide),mul_one,mul_zero,mul_zero,add_zero,add_zero] at h1
  have hf : Nat.card (fixedPoints Q (Space Q v)) = v 0 + v 1 := by
    rw [card_fixed_space,Fin.sum_univ_three]
    change v 0 * Nat.card (fixedPoints Q (A ⧸ (⊤ : Subgroup A))) +
      v 1 * Nat.card (fixedPoints Q (A ⧸ Q.toSubgroup)) +
      v 2 * Nat.card (fixedPoints Q (A ⧸ (⊥ : Subgroup A))) = _
    rw [fixed_top,fixed_self Q hn,fixed_empty _ ⊥ (by rw [card_bot,hq]; decide)]
    simp
  rw [hf,hu] at hF
  have hv : v 1 = 3 ∧ v 2 = 2 := by
    have hcases : v 1 = 3 ∨ v 1 = 8 ∨ v 1 = 13 := by omega
    rcases hcases with h | h | h
    · exact ⟨h,by omega⟩
    · rw [h] at hF
      exact ((by decide : ¬ (1+8) ∣ 120) hF).elim
    · rw [h] at hF
      exact ((by decide : ¬ (1+13) ∣ 120) hF).elim
  refine ⟨fun i => ?_,by rw [hf,hu,hv.1]⟩
  fin_cases i <;> simp [hu,hv.1,hv.2]

end Erdos1160.Order7920

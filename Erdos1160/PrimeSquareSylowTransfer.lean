module

public import Erdos1160.SplitActionCount
import Erdos1160.SylowCore
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Transfer

/-!
# Split extensions with prime-square Sylow subgroup

If the Sylow count is one, a coprime complement exists. If the Sylow count
is its full index, the Sylow subgroup is abelian and self-normalizing, so
Burnside transfer gives a normal complement.
-/

@[expose] public section

namespace Erdos1160

/-- When the only admissible Sylow counts are one and the full index,
an abelian Sylow subgroup of prime-square order gives one of two split types. -/
theorem split_prime_sq_mul_of_sylow_count_eq_one_or_index {p m : ℕ} [Fact p.Prime]
    (hcop : p.Coprime m)
    (hcount : ∀ d, d ∣ m → d ≡ 1 [MOD p] → d = 1 ∨ d = m)
    (G : FiniteGrp.{0}) (hG : Nat.card G = p ^ 2 * m) :
    (∃ N Q : FiniteGrp.{0}, Nat.card N = p ^ 2 ∧ Nat.card Q = m ∧
      HasSplitPresentation N Q G) ∨
    (∃ N Q : FiniteGrp.{0}, Nat.card N = m ∧ Nat.card Q = p ^ 2 ∧
      HasSplitPresentation N Q G) := by
  let hp : p.Prime := Fact.out
  let P : Sylow p G := default
  obtain ⟨hP, hindex⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P hG (hp.coprime_iff_not_dvd.mp hcop)
  have hs := hcount (Nat.card (Sylow p G)) (hindex ▸ P.card_dvd_index)
    (card_sylow_modEq_one p G)
  rcases hs with h | h
  · let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : (P : Subgroup G).Normal := P.normal_of_subsingleton
    have hNcop : Nat.Coprime (Nat.card P) P.index := by
      rw [hP, hindex]
      exact hcop.pow_left 2
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hNcop
    exact Or.inl ⟨FiniteGrp.of P, FiniteGrp.of Q, hP, hQ.symm.index_eq_card.symm.trans hindex,
      _, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩
  · let H := Subgroup.normalizer (P : Set G)
    have hHidx : H.index = m := P.card_eq_index_normalizer.symm.trans h
    have hH := H.card_mul_index
    rw [hHidx, hG] at hH
    have hm : 0 < m := h ▸ Nat.card_pos (α := Sylow p G)
    have hHcard : Nat.card H = p ^ 2 := Nat.eq_of_mul_eq_mul_right hm hH
    have hEq : (P : Subgroup G) = H := Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer
      (hHcard.trans hP.symm).le
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
    have hcentral : H ≤ Subgroup.centralizer (P : Set G) := by
      rw [← hEq]
      exact Subgroup.le_centralizer (H := (P : Subgroup G))
    let K := (MonoidHom.transferSylow P hcentral).ker
    have hcomp : K.IsComplement' (P : Subgroup G) :=
      MonoidHom.ker_transferSylow_isComplement' P hcentral
    exact Or.inr ⟨FiniteGrp.of K, FiniteGrp.of P, hcomp.index_eq_card.symm.trans hindex, hP,
      _, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm⟩⟩

/-- info: 'Erdos1160.split_prime_sq_mul_of_sylow_count_eq_one_or_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_prime_sq_mul_of_sylow_count_eq_one_or_index

end Erdos1160

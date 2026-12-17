module

public import Erdos1160.MarkedOuterActionSylowDefectCount
public import Erdos1160.FrattiniSylowThree
import Erdos1160.FrattiniCoordinates
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SmallPrimeNormalTwo
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Marked outer actions on binary kernels of order at most 32 -/

@[expose] public section

namespace Erdos1160

private theorem small_binary_odd_sylow_le {N : Type} [Group N] [Finite N] {a p : ℕ}
    [Fact p.Prime] (hN : Nat.card N = 2 ^ a) (ha : a ≤ 5) (hp : p ≠ 2)
    (S : Sylow p (MulAut N)) : Nat.card S ≤ if a ≤ 4 then 9 else 31 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hprime : p.Prime := Fact.out
  have hd := rank_le_of_card_two_pow N hN
  have hdiv := card_sylow_mulAut_dvd_gl_prime_part hp (IsPGroup.of_card hN) S
  apply (Nat.le_of_dvd (pow_pos hprime.pos _) hdiv).trans
  by_cases hpd : p ∣ Higman.glCard (Group.rank N)
  · have hp0 : Higman.glCard (Group.rank N) ≠ 0 := by
      have h : ∀ d : Fin 6, Higman.glCard d ≠ 0 := by decide +kernel
      exact h ⟨Group.rank N, by omega⟩
    have hmem := Nat.mem_primeFactors.mpr ⟨hprime, hpd, hp0⟩
    have hset : ∀ d : Fin 6, (Higman.glCard d).primeFactors ⊆ {2, 3, 5, 7, 31} := by decide +kernel
    have hcases := hset ⟨Group.rank N, by omega⟩ hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
    have hc : ∀ d : Fin 6, ∀ q ∈ ({3, 5, 7, 31} : Finset ℕ),
        q ^ (Higman.glCard d).factorization q ≤ if d.val ≤ 4 then 9 else 31 := by decide +kernel
    have hq : p ∈ ({3, 5, 7, 31} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hcases.resolve_left hp
    have hval := hc ⟨Group.rank N, by omega⟩ p hq
    change p ^ (Higman.glCard (Group.rank N)).factorization p ≤ if Group.rank N ≤ 4 then 9 else 31 at hval
    by_cases h4 : a ≤ 4
    · rw [ite_eq_left h4]
      rwa [ite_eq_left (hd.trans h4)] at hval
    · rw [ite_eq_right h4]
      exact hval.trans (by split <;> decide)
  · rw [Nat.factorization_eq_zero_of_not_dvd hpd, pow_zero]
    split_ifs <;> decide

/-- The largest automorphism group at order 16 is attained by the elementary group. -/
theorem card_mulAut_of_order_sixteen_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 16) : Nat.card (MulAut N) ≤ 20160 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 N := IsPGroup.of_card (n := 4) hN
  have hRank := rank_le_of_card_two_pow N (a := 4) hN
  by_cases h : Group.rank N ≤ 3
  · exact (card_mulAut_le_card_pow_rank N).trans (by
      rw [hN]; exact (Nat.pow_le_pow_right (by decide) h).trans (by decide))
  · have hr : Group.rank N = 4 := by omega
    let q := QuotientGroup.mk' (frattini N)
    have hsize : Nat.card N = Nat.card (N ⧸ frattini N) := by
      rw [card_frattini_quotient_two_pow_rank hP, hN, hr]
      decide
    have hbij : Function.Bijective q :=
      (Nat.bijective_iff_surjective_and_card q).mpr ⟨QuotientGroup.mk'_surjective _, hsize⟩
    let e := MulEquiv.ofBijective q hbij
    rw [Nat.card_congr (MulAut.congr e).toEquiv, card_mulAut_frattini_quotient_eq_glCard hP, hr]
    decide +kernel

/-- The odd part of the action is conjugated to representatives before the additional generators
and the relators of a binary Sylow subgroup are counted. -/
theorem gWith_extension_small_binary_marked_le
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    {a : ℕ} (hN : Nat.card N = 2 ^ a) (ha : a ≤ 5) (H : Subgroup Q) [Group.IsSolvable H]
    {t : ℕ} (x : Fin t → Q) (hgen : H ⊔ Subgroup.closure (Set.range x) = ⊤)
    (hH : Nat.card H = 21) {b : ℕ} (P : Subgroup Q) (hP : Nat.card P = 2 ^ b)
    (hIndex : (Nat.card N).Coprime P.index) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      ((if a ≤ 4 then 9 else 31) ^ 2 * Nat.card (MulAut N) ^ t) * (2 ^ a) ^ (b + 1).choose 2 := by
  classical
  let O := MulAut N ⧸ (MulAut.conj : N →* MulAut N).range
  let π : MulAut N →* O := QuotientGroup.mk' _
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  let : Finite (MulAut N) := Finite.of_injective (fun α : MulAut N => (α : N → N))
    DFunLike.coe_injective
  let : Finite O := Finite.of_surjective π hπ
  have hB (p : ℕ) (S : Subgroup O) (hp : p.Prime) (hp2 : p ≠ 2) (hS : IsPGroup p S) :
      Nat.card S ≤ if a ≤ 4 then 9 else 31 := by
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨R, hR⟩ := hS.exists_le_sylow
    obtain ⟨T, hT⟩ := Sylow.mapSurjective_surjective hπ p R
    have hmap : (R : Subgroup O) = (T : Subgroup (MulAut N)).map π := by
      rw [← hT, Sylow.coe_mapSurjective]
    calc
      Nat.card S ≤ Nat.card (R : Subgroup O) := Subgroup.card_le_of_le hR
      _ = Nat.card ((T : Subgroup (MulAut N)).map π) := by rw [hmap]
      _ ≤ Nat.card T := Nat.le_of_dvd Nat.card_pos (Subgroup.card_map_dvd (H := (T : Subgroup (MulAut N))) π)
      _ ≤ _ := small_binary_odd_sylow_le hN ha hp2 T
  obtain ⟨I, hI, ψ, hcard, hcover⟩ := exists_hom_representatives_of_solvable_odd_subgroup
    (A := O) H x hgen (hH ▸ (by decide : Odd 21)) _ hB
  let A : Set (Q →* O) := Set.range ψ
  have hA (f : Q →* O) : ∃ u : O, (MulAut.conj u).toMonoidHom.comp f ∈ A := by
    obtain ⟨i, u, hi⟩ := hcover f
    exact ⟨u, i, hi.symm⟩
  let q : H ⊕ Fin t → Q := Sum.elim Subtype.val x
  have hq : Subgroup.closure (Set.range q) = ⊤ := by
    change Subgroup.closure (Set.range (Sum.elim (Subtype.val : H → Q) x)) = ⊤
    rw [Set.Sum.elim_range, Subtype.range_val, Subgroup.closure_union, Subgroup.closure_eq, hgen]
  have h := gWith_extension_le_of_outer_action_cover_and_sylow_defects N Q q hq A hA P hP hIndex
  have hcardA : Nat.card A ≤ Nat.card I :=
    Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := ψ))
  have hc := hcardA.trans hcard
  rw [hH, show (21 : ℕ).primeFactorsList.length = 2 by decide +kernel] at hc
  apply h.trans
  rw [hN]
  exact Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.card_le_card_of_surjective π hπ) _)))

end Erdos1160

module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.PrimeSquareAutRank
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Quotient representatives at odd part prime square

An odd Hall subgroup that contains its centralizer gives a faithful
action of the binary complement. After transporting the Hall subgroup
to one of the two prime-square models, conjugacy places that action
inside a fixed Sylow two subgroup of its automorphism group.
-/

public section

open CategoryTheory

namespace Erdos1160

local instance primeSquareQuotientCoverPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open scoped Pointwise in
private theorem exists_faithful_complement_in_sylow
    {G A : Type} [Group G] [Finite G] [Group A] [Finite A] {u : ℕ}
    (H : Subgroup G) [H.Normal] (hidx : H.index = 2 ^ u)
    (hcop : Nat.Coprime (Nat.card H) H.index)
    (hcentral : Subgroup.centralizer (H : Set G) ≤ H)
    (eH : H ≃* A) (S : Sylow 2 (MulAut A)) :
    ∃ L : Subgroup S, Nat.card L = 2 ^ u ∧
      Nonempty (G ≃* A ⋊[S.toSubgroup.subtype.comp L.subtype] L) := by
  classical
  let : Finite (MulAut A) := Finite.of_injective
    (fun e : MulAut A => (e : A → A)) DFunLike.coe_injective
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hcardK : Nat.card K = 2 ^ u := hK.symm.index_eq_card.symm.trans hidx
  have hnorm : K ≤ Subgroup.normalizer (H : Set G) := H.normalizer_eq_top ▸ le_top
  let ι : K →* Subgroup.normalizer (H : Set G) := Subgroup.inclusion hnorm
  let φ : K →* MulAut H := H.normalizerMonoidHom.comp ι
  have hφ : Function.Injective φ := by
    apply (MonoidHom.ker_eq_bot_iff φ).1
    rw [Subgroup.eq_bot_iff_forall]
    intro k hk
    have hker : ι k ∈ H.normalizerMonoidHom.ker := hk
    rw [H.normalizerMonoidHom_ker] at hker
    have hc : (k : G) ∈ Subgroup.centralizer (H : Set G) := hker
    have hint : (k : G) ∈ H ⊓ K := ⟨hcentral hc, k.property⟩
    rw [hK.disjoint.eq_bot, Subgroup.mem_bot] at hint
    exact Subtype.ext hint
  let ψ : K →* MulAut A := (MulAut.congr eH).toMonoidHom.comp φ
  have hψ : Function.Injective ψ := (MulAut.congr eH).injective.comp hφ
  have hKtwo : IsPGroup 2 K := IsPGroup.of_card hcardK
  obtain ⟨T, hT⟩ := (hKtwo.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (MulAut A) T S
  let χ : K →* MulAut A := (MulAut.conj g).toMonoidHom.comp ψ
  have hχ (k : K) : χ k ∈ S.toSubgroup := by
    rw [← hg]
    change χ k ∈ ((g • T : Sylow 2 (MulAut A)) : Set (MulAut A))
    rw [Sylow.coe_smul]
    exact Set.smul_mem_smul_set (hT ⟨k, rfl⟩)
  let χS : K →* S := χ.codRestrict S.toSubgroup hχ
  have hχS : Function.Injective χS := fun _ _ he =>
    hψ ((MulAut.conj g).injective (congrArg Subtype.val he))
  let L := χS.range
  let eK : K ≃* L := MonoidHom.ofInjective hχS
  refine ⟨L, (Nat.card_congr eK.toEquiv.symm).trans hcardK, ?_⟩
  refine ⟨(SemidirectProduct.mulEquivSubgroup hK).symm.trans
    (SemidirectProduct.congr (φ₁ := φ) (eH.trans g) eK ?_)⟩
  intro k
  ext h
  change g (eH (φ k h)) =
    g (eH (φ k (eH.symm (g.symm (g (eH h))))))
  rw [g.symm_apply_apply, eH.symm_apply_apply]

private def primeSquareQuotientKernel (p : ℕ) [Fact p.Prime] : Bool → FiniteGrp := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact fun i => match i with
    | false => FiniteGrp.of (Multiplicative (ZMod (p ^ 2)))
    | true => FiniteGrp.of (Multiplicative (ZMod p × ZMod p))

private theorem card_primeSquareQuotientKernel (p : ℕ) [Fact p.Prime] (i : Bool) :
    Nat.card (primeSquareQuotientKernel p i) = p ^ 2 := by
  cases i
  · change Nat.card (Multiplicative (ZMod (p ^ 2))) = _
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · change Nat.card (Multiplicative (ZMod p × ZMod p)) = _
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, pow_two]

/-- A finite family of split quotient representatives at a fixed
binary exponent. -/
structure PrimeSquareQuotientCover (p u : ℕ) where
  Index : Type
  finiteIndex : Finite Index
  kernel : Index → FiniteGrp
  complement : Index → FiniteGrp
  action (i : Index) : complement i →* MulAut (kernel i)
  card_index_le : Nat.card Index ≤ 2 * (2 * p ^ 2) ^ 3
  card_kernel (i : Index) : Nat.card (kernel i) = p ^ 2
  card_complement (i : Index) : Nat.card (complement i) = 2 ^ u
  rank_complement (i : Index) : Group.rank (complement i) ≤ min 3 u
  covers {G : Type} [Group G] [Finite G] (hG : Nat.card G = 2 ^ u * p ^ 2)
    (H : Subgroup G) [H.Normal] (hH : Nat.card H = p ^ 2)
    (hcentral : Subgroup.centralizer (H : Set G) ≤ H) :
    ∃ i, Nonempty (G ≃* kernel i ⋊[action i] complement i)
  binary_le_of_nonempty : Nonempty Index → 2 ^ u ≤ 2 * p ^ 2

/-- At a fixed binary exponent, at most `2 * (2 * p ^ 2)^3`
split representatives suffice for groups whose normal Hall subgroup
of order `p^2` contains its centralizer. -/
noncomputable def primeSquareQuotientCover (p u : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    PrimeSquareQuotientCover p u := by
  classical
  have hp : p.Prime := Fact.out
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hodd := hp.odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hodd
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let A := primeSquareQuotientKernel p
  let (i : Bool) : Finite (MulAut (A i)) := Finite.of_injective
    (fun e : MulAut (A i) => (e : A i → A i)) DFunLike.coe_injective
  let S (i : Bool) : Sylow 2 (MulAut (A i)) := Classical.choice inferInstance
  have hsize (i : Bool) : Nat.card (S i) ≤ 2 * p ^ 2 := by
    have hi : Nat.card (A i) = p ^ 2 := card_primeSquareQuotientKernel p i
    rcases hp4 with hmod | hmod
    · exact (card_sylow_two_mulAut_prime_square_le_of_mod_four_eq_one hmod hi (S i)).trans
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.sub_le _ _) 2))
    · calc
        Nat.card (S i) ≤ 4 * (p + 1) :=
          card_sylow_two_mulAut_prime_square_le_of_mod_four_eq_three hmod hi (S i)
        _ ≤ 2 * (3 * p) := by omega
        _ ≤ 2 * p ^ 2 := by
          rw [pow_two]
          exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p hp3)
  have hrank (i : Bool) (L : Subgroup (S i)) : Group.rank L ≤ 3 :=
    rank_subgroup_sylow_two_mulAut_prime_square_le_three hp2
      (card_primeSquareQuotientKernel p i) (S i) L
  let Seq := Σ i : Bool, Fin 3 → S i
  let L (t : Seq) := Subgroup.closure (Set.range t.2)
  let Code := {t : Seq // Nat.card (L t) = 2 ^ u}
  let : Finite Code := inferInstanceAs (Finite {t : Seq // Nat.card (L t) = 2 ^ u})
  refine {
    Index := Code
    finiteIndex := inferInstance
    kernel := fun t => A t.val.1
    complement := fun t => FiniteGrp.of (L t.val)
    action := fun t => (S t.val.1).toSubgroup.subtype.comp (L t.val).subtype
    card_index_le := ?_
    card_kernel := fun t => card_primeSquareQuotientKernel p t.val.1
    card_complement := Subtype.property
    rank_complement := fun t => le_min (hrank _ _) (rank_le_of_card_two_pow _ t.property)
    covers := ?_
    binary_le_of_nonempty := ?_ }
  · calc
      Nat.card Code ≤ Nat.card Seq := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = ∑ i : Bool, Nat.card (Fin 3 → S i) := Nat.card_sigma
      _ ≤ ∑ _ : Bool, (2 * p ^ 2) ^ 3 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Nat.card_fun, Nat.card_fin]
        exact Nat.pow_le_pow_left (hsize i) 3
      _ = _ := by simp
  · intro G _ _ hG H hNormal hH hcentral
    change ∃ t : Code, Nonempty
      (G ≃* A t.val.1 ⋊[(S t.val.1).toSubgroup.subtype.comp (L t.val).subtype] (L t.val))
    let : H.Normal := hNormal
    have hidx : H.index = 2 ^ u := by
      have h := H.card_mul_index
      rw [hH, hG, mul_comm (2 ^ u) (p ^ 2)] at h
      exact Nat.mul_left_cancel (pow_pos hp.pos _) h
    have hcop : Nat.Coprime (Nat.card H) H.index := by
      rw [hH, hidx]
      exact ((Nat.coprime_two_left.2 (hp.odd_of_ne_two hp2)).symm.pow_left 2).pow_right u
    have hmodel : ∃ i, Nonempty (H ≃* A i) := by
      have hmodels := mulEquiv_prime_square_models hp hH
      rcases hmodels with hc | he
      · exact ⟨false, hc⟩
      · exact ⟨true, he⟩
    obtain ⟨i, ⟨eH⟩⟩ := hmodel
    have hcomplement := exists_faithful_complement_in_sylow H hidx hcop hcentral eH (S i)
    obtain ⟨M, hM, hG'⟩ := hcomplement
    have htriple := exists_generating_triple_subgroup_sylow_two_mulAut_prime_square hp2
      (card_primeSquareQuotientKernel p i) (S i) M
    obtain ⟨g, hg⟩ := htriple
    let t : Seq := ⟨i, g⟩
    have ht : L t = M := hg
    refine ⟨⟨t, ht.symm ▸ hM⟩, ?_⟩
    change Nonempty (G ≃* A i ⋊[(S i).toSubgroup.subtype.comp (L t).subtype] (L t))
    subst M
    exact hG'
  · rintro ⟨t⟩
    rw [← t.property]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (hsize t.val.1)

end Erdos1160

/-- info: 'Erdos1160.primeSquareQuotientCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.primeSquareQuotientCover

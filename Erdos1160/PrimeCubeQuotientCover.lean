module

public import Erdos1160.PrimeCubeCount
public import Erdos1160.PrimeSquareQuotientCover
import all Erdos1160.PrimeSquareAutRank
import all Erdos1160.PrimeSquareQuotientCover

/-!
# Quotient representatives at odd part prime cube

Choose one representative of each Hall subgroup class, then count the
faithful binary complements inside a fixed Sylow automorphism subgroup
of that representative.
-/

public section

open CategoryTheory

namespace Erdos1160

local instance primeCubeQuotientCoverPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem exists_tuple_subgroup_of_rank_le {A : Type} [Group A] [Finite A]
    {d : ℕ} (L : Subgroup A) (hL : Group.rank L ≤ d) :
    ∃ q : Fin d → A, Subgroup.closure (Set.range q) = L := by
  have htuple := exists_generating_tuple_of_rank_le hL
  obtain ⟨q, hq⟩ := htuple
  refine ⟨L.subtype ∘ q, ?_⟩
  rw [Set.range_comp, ← MonoidHom.map_closure, hq, Subgroup.map_top, Subgroup.range_subtype]

/-- A finite family of split quotient representatives with odd part
`p^3` and a fixed binary exponent. -/
structure PrimeCubeQuotientCover (p u : ℕ) where
  Index : Type
  finiteIndex : Finite Index
  kernel : Index → FiniteGrp
  complement : Index → FiniteGrp
  action (i : Index) : complement i →* MulAut (kernel i)
  card_index_le : Nat.card Index ≤ p ^ 4 * (2 * p ^ 3) ^ 4
  card_kernel (i : Index) : Nat.card (kernel i) = p ^ 3
  card_complement (i : Index) : Nat.card (complement i) = 2 ^ u
  rank_complement (i : Index) : Group.rank (complement i) ≤ min 4 u
  covers {G : Type} [Group G] [Finite G] (hG : Nat.card G = 2 ^ u * p ^ 3)
    (H : Subgroup G) [H.Normal] (hH : Nat.card H = p ^ 3)
    (hcentral : Subgroup.centralizer (H : Set G) ≤ H) :
    ∃ i, Nonempty (G ≃* kernel i ⋊[action i] complement i)
  binary_le_of_nonempty : Nonempty Index → 2 ^ u ≤ 2 * p ^ 3

/-- Bounds on the Sylow automorphism groups give a fixed cover of all
split quotients with self-centralizing normal Hall subgroup of order
`p^3`. A tuple of four automorphisms records each complement. -/
noncomputable def primeCubeQuotientCoverOfSylowBounds (p u : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hsize : ∀ (A : FiniteGrp.{0}), Nat.card A = p ^ 3 → ∀ S : Sylow 2 (MulAut A),
      Nat.card S ≤ 2 * p ^ 3)
    (hrank : ∀ (A : FiniteGrp.{0}), Nat.card A = p ^ 3 → ∀ (S : Sylow 2 (MulAut A))
      (L : Subgroup S), Group.rank L ≤ 4) :
    PrimeCubeQuotientCover p u := by
  classical
  have hp : p.Prime := Fact.out
  let C := cls '' {A : FiniteGrp | Nat.card A = p ^ 3}
  let : Finite C := (classes_finite (p ^ 3)).to_subtype
  let I := Fin (Nat.card C)
  let e : I ≃ C := (Finite.equivFin C).symm
  have hrep (i : I) : ∃ A : FiniteGrp.{0}, Nat.card A = p ^ 3 ∧ cls A = e i :=
    (e i).property
  choose A hA hAc using hrep
  have hcardC : Nat.card C ≤ p ^ 4 := by
    change g (p ^ 3) ≤ p ^ 4
    have hsmall : p ≤ p ^ 3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 3)
    calc
      _ ≤ p + p ^ 3 := g_prime_cube_le hp
      _ ≤ p ^ 3 + p ^ 3 := Nat.add_le_add_right hsmall _
      _ = 2 * p ^ 3 := (two_mul _).symm
      _ ≤ p * p ^ 3 := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ 4 := (pow_succ' p 3).symm
  let (c : I) : Finite (MulAut (A c)) := Finite.of_injective
    (fun e : MulAut (A c) => (e : A c → A c)) DFunLike.coe_injective
  let S (c : I) : Sylow 2 (MulAut (A c)) := Classical.choice inferInstance
  let Seq := Σ c : I, Fin 4 → S c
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
    card_kernel := fun t => hA t.val.1
    card_complement := Subtype.property
    rank_complement := fun t =>
      le_min (hrank _ (hA _) _ _) (rank_le_of_card_two_pow _ t.property)
    covers := ?_
    binary_le_of_nonempty := ?_ }
  · calc
      Nat.card Code ≤ Nat.card Seq := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = ∑ c : I, Nat.card (Fin 4 → S c) := Nat.card_sigma
      _ ≤ ∑ _ : I, (2 * p ^ 3) ^ 4 := by
        apply Finset.sum_le_sum
        intro c _
        rw [Nat.card_fun, Nat.card_fin]
        exact Nat.pow_le_pow_left (hsize (A c) (hA c) (S c)) 4
      _ = Nat.card C * (2 * p ^ 3) ^ 4 := by
        simp only [I, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := Nat.mul_le_mul_right _ hcardC
  · intro G _ _ hG H hNormal hH hcentral
    change ∃ t : Code, Nonempty
      (G ≃* A t.val.1 ⋊[(S t.val.1).toSubgroup.subtype.comp (L t.val).subtype] (L t.val))
    let : H.Normal := hNormal
    have hidx : H.index = 2 ^ u := by
      have h := H.card_mul_index
      rw [hH, hG, mul_comm (2 ^ u) (p ^ 3)] at h
      exact Nat.mul_left_cancel (pow_pos hp.pos _) h
    have hcop : Nat.Coprime (Nat.card H) H.index := by
      rw [hH, hidx]
      exact ((Nat.coprime_two_left.2 (hp.odd_of_ne_two hp2)).symm.pow_left 3).pow_right u
    let B := FiniteGrp.of H
    let c : I := e.symm ⟨cls B, B, hH, rfl⟩
    have hc : (e c).val = cls B := by simp [c]
    have he := (cls_eq_iff B (A c)).mp ((hAc c).trans hc).symm
    obtain ⟨eH⟩ := he
    have hcomplement := exists_faithful_complement_in_sylow H hidx hcop hcentral eH (S c)
    obtain ⟨M, hM, hG'⟩ := hcomplement
    have htuple := exists_tuple_subgroup_of_rank_le M (hrank (A c) (hA c) (S c) M)
    obtain ⟨q, hq⟩ := htuple
    let t : Seq := ⟨c, q⟩
    have ht : L t = M := hq
    refine ⟨⟨t, ht.symm ▸ hM⟩, ?_⟩
    change Nonempty (G ≃* A c ⋊[(S c).toSubgroup.subtype.comp (L t).subtype] (L t))
    subst M
    exact hG'
  · rintro ⟨t⟩
    rw [← t.property]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (hsize _ (hA t.val.1) (S t.val.1))

end Erdos1160

/-- info: 'Erdos1160.primeCubeQuotientCoverOfSylowBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.primeCubeQuotientCoverOfSylowBounds

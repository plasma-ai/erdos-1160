module

public import Erdos1160.PrimeCubeQuotientCover
import all Erdos1160.PrimeCubeQuotientCover
import all Erdos1160.PrimeSquareQuotientCover

/-!
# Quotient representatives with a self-centralizing odd Hall subgroup

Fix one representative of each Hall subgroup class. Conjugacy of Sylow
subgroups places each faithful complement action in a fixed binary
Sylow subgroup of the corresponding automorphism group.
-/

public section

open CategoryTheory

namespace Erdos1160

local instance oddHallQuotientCoverPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The representatives at odd order `h` and binary exponent `u`,
given a Sylow automorphism order bound `b` and generator bound `d`. -/
structure OddHallQuotientCover (h u d b : ℕ) where
  Index : Type
  finiteIndex : Finite Index
  kernel : Index → FiniteGrp
  complement : Index → FiniteGrp
  action (i : Index) : complement i →* MulAut (kernel i)
  card_index_le : Nat.card Index ≤ g h * b ^ d
  card_kernel (i : Index) : Nat.card (kernel i) = h
  card_complement (i : Index) : Nat.card (complement i) = 2 ^ u
  rank_complement (i : Index) : Group.rank (complement i) ≤ min d u
  covers {G : Type} [Group G] [Finite G] (hG : Nat.card G = 2 ^ u * h)
    (H : Subgroup G) [H.Normal] (hH : Nat.card H = h)
    (hcentral : Subgroup.centralizer (H : Set G) ≤ H) :
    ∃ i, Nonempty (G ≃* kernel i ⋊[action i] complement i)
  binary_le_of_nonempty : Nonempty Index → 2 ^ u ≤ b

/-- Ordered generator tuples in the chosen Sylow automorphism groups
give a finite cover of the split quotients at one binary exponent. -/
noncomputable def oddHallQuotientCoverOfSylowBounds (h u d b : ℕ) (hodd : Odd h)
    (hsize : ∀ (A : FiniteGrp.{0}), Nat.card A = h → ∀ S : Sylow 2 (MulAut A),
      Nat.card S ≤ b)
    (hrank : ∀ (A : FiniteGrp.{0}), Nat.card A = h → ∀ (S : Sylow 2 (MulAut A))
      (L : Subgroup S), Group.rank L ≤ d) :
    OddHallQuotientCover h u d b := by
  classical
  let C := cls '' {A : FiniteGrp | Nat.card A = h}
  let : Finite C := (classes_finite h).to_subtype
  let I := Fin (Nat.card C)
  let e : I ≃ C := (Finite.equivFin C).symm
  have hrep (i : I) : ∃ A : FiniteGrp.{0}, Nat.card A = h ∧ cls A = e i :=
    (e i).property
  choose A hA hAc using hrep
  let (c : I) : Finite (MulAut (A c)) := Finite.of_injective
    (fun e : MulAut (A c) => (e : A c → A c)) DFunLike.coe_injective
  let S (c : I) : Sylow 2 (MulAut (A c)) := Classical.choice inferInstance
  let Seq := Σ c : I, Fin d → S c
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
      _ = ∑ c : I, Nat.card (Fin d → S c) := Nat.card_sigma
      _ ≤ ∑ _ : I, b ^ d := by
        apply Finset.sum_le_sum
        intro c _
        rw [Nat.card_fun, Nat.card_fin]
        exact Nat.pow_le_pow_left (hsize (A c) (hA c) (S c)) d
      _ = g h * b ^ d := by
        change (∑ _ : I, b ^ d) = Nat.card C * b ^ d
        simp only [I, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  · intro G _ _ hG H hNormal hH hcentral
    change ∃ t : Code, Nonempty
      (G ≃* A t.val.1 ⋊[(S t.val.1).toSubgroup.subtype.comp (L t.val).subtype] (L t.val))
    let : H.Normal := hNormal
    have hidx : H.index = 2 ^ u := by
      have hc := H.card_mul_index
      rw [hH, hG, mul_comm (2 ^ u) h] at hc
      exact Nat.mul_left_cancel hodd.pos hc
    have hcop : Nat.Coprime (Nat.card H) H.index := by
      rw [hH, hidx]
      exact hodd.coprime_two_right.pow_right u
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

/-- info: 'Erdos1160.oddHallQuotientCoverOfSylowBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddHallQuotientCoverOfSylowBounds

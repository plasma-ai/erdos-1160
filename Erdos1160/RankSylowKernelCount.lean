module

public import Erdos1160.PresentedSubgroupDefectCount
public import Erdos1160.BinaryAbelianizationRelatorCount
public import Erdos1160.RestrictedQuotientExtensionCount
import all Erdos1160.InductiveSplitKernelWindow
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

/-! # Counting binary kernel extensions by the Sylow rank of the quotient -/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Among binary groups of order at most two to the power z and generator rank
at most D, this bounds the number of defining relators when D ≤ z. -/
def sylowRelatorBudget (D z : ℕ) : ℕ := (D+1).choose 2 + D*(z-D)

private theorem sylowRelatorBudget_le {d b u D z : ℕ} (hdb : d ≤ b) (hbu : b ≤ u)
    (huz : u ≤ z) (hdD : d ≤ D) (hDz : D ≤ z) :
    (d+1).choose 2 + d*(u-b) ≤ sylowRelatorBudget D z := by
  apply (Nat.cast_le (α := ℝ)).mp
  unfold sylowRelatorBudget
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_choose_two, Nat.cast_choose_two,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hbu, Nat.cast_sub hDz]
  push_cast
  have h (m n : ℕ) (h : m ≤ n) : (m : ℝ) ≤ n := by exact_mod_cast h
  have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr (h _ _ huz))
  have hb := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr (h _ _ hdb))
  have hc := mul_nonneg (sub_nonneg.mpr (h _ _ hdD))
    (show (0:ℝ) ≤ 2*(z:ℝ)-(D:ℝ)-(d:ℝ)+1 by linarith only [h _ _ hDz, h _ _ hdD])
  nlinarith only [ha, hb, hc]

/-- The generators of a binary Sylow subgroup can be chosen within the given rank. -/
def HasBoundedSylowGeneratorRank (D : ℕ) (Q : FiniteGrp.{0}) : Prop :=
  ∃ P : Sylow 2 Q, Group.rank P ≤ D

/-- An extension of the given kernel and quotient orders with a bound on the
quotient Sylow generator rank. -/
def HasBoundedRankSylowKernelOrders (D r v : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = v ∧ HasBoundedSylowGeneratorRank D Q ∧
    ExtensionOfKernelOrder (2^r) Q E

private theorem gWith_fixed_boundedRankSylowKernel_le (N Q : FiniteGrp.{0}) {D r z : ℕ}
    (hN : Nat.card N = 2^r) (hQ : Nat.card Q ≤ 2^z) (hD : D ≤ z) (P : Sylow 2 Q)
    (hd : Group.rank P ≤ D) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N*Nat.card Q) ≤
      2^(r^2*z+r*sylowRelatorBudget D z) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let u := (Nat.card Q).factorization 2
  have hP : Nat.card P = 2^u := P.card_eq_multiplicity
  have hi : (Nat.card N).Coprime P.index :=
    hN ▸ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr P.not_dvd_index).pow_left _
  have hu : u ≤ z := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hP ▸ (Nat.card_le_card_of_injective P.toSubgroup.subtype Subtype.val_injective).trans hQ)
  let π : P →* Abelianization P := Abelianization.of
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  let : Finite (Abelianization P) := Finite.of_surjective π hπ
  obtain ⟨b, hb, hAb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show Nat.card (Abelianization P) ∣ 2^u from hP ▸ Subgroup.card_dvd_of_surjective hπ)
  obtain ⟨v⟩ := frattini_binary_coordinates (IsPGroup.of_card hP)
  have hc := Abelianization.commutator_subset_ker (v.toMonoidHom.comp (QuotientGroup.mk' (frattini P)))
  rw [MonoidHom.ker_comp_of_injective _ _ v.injective, QuotientGroup.ker_mk'] at hc
  have hdb : Group.rank P ≤ b := (rank_eq_rank_quotient_of_le_frattini _ hc).le.trans
    (rank_le_order_bits (FiniteGrp.of (Abelianization P)) hAb.le)
  obtain ⟨J, hJ, f, hf, rel, hrel, hcard⟩ := exists_binary_abelianization_relators hP hAb
  let : Finite J := hJ
  let a (i : Fin (Group.rank P)) := f (FreeGroup.of i)
  have hf' : FreeGroup.lift a = f := FreeGroup.ext_hom _ _ (fun i => by simp [a])
  have hgenP : closure (Set.range a) = ⊤ :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mp (hf' ▸ hf)
  obtain ⟨s,hs,hgen⟩ := Group.rank_spec Q
  let q (i : s) : Q := i.val
  have hg : closure (Set.range q) = ⊤ := by
    have hq : Set.range q = (s : Set Q) := Set.ext fun x => ⟨fun ⟨i,hi⟩ => hi ▸ i.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
    rwa [hq]
  let A : Set (s → MulAut N) := Set.univ
  have h := gWith_extension_le_of_presented_subgroup_defects N Q q hg A P a hgenP rel (hf' ▸ hrel) hi
  have hcover := Higman.gWith_le_of_order_cover (P := fun E => Nonempty (GroupExtension N E Q))
    (n := Nat.card N*Nat.card Q) (Q := fun E => ∃ S : GroupExtension N E Q, ∃ l : s → E,
      (∀ i, S.rightHom (l i) = q i) ∧ (fun i => S.conjAct (l i)) ∈ A) (by
        rintro E _ ⟨S⟩
        choose l hl using fun i => S.rightHom_surjective (q i)
        exact ⟨S,l,hl,Set.mem_univ _⟩)
  apply (hcover.trans h).trans
  have ha : Nat.card A ≤ 2^(r^2*z) := by
    rw [show Nat.card A = Nat.card (s → MulAut N) from Nat.card_congr (Equiv.Set.univ _),
      Nat.card_fun,Nat.card_eq_fintype_card (α := ↥s),Fintype.card_coe,hs]
    simpa only [pow_two,←pow_mul] using
      (Nat.pow_le_pow_left (card_mulAut_le_of_card_two_pow N hN) _).trans
        (Nat.pow_le_pow_right (pow_pos (Nat.two_pow_pos r) r) (rank_le_order_bits Q hQ))
  have hz : Nat.card (center N) ≤ 2^r :=
    (Nat.card_le_card_of_injective (center N).subtype Subtype.val_injective).trans_eq hN
  rw [pow_add, pow_mul 2 r, hcard]
  exact Nat.mul_le_mul ha ((Nat.pow_le_pow_left hz _).trans
    (Nat.pow_le_pow_right (Nat.two_pow_pos r) (sylowRelatorBudget_le hdb hb hu hd hD)))

/-- All realized extensions with the prescribed order and rank constraints pay
one action count and the relator budget for their Sylow subgroup. -/
theorem gWith_boundedRankSylowKernelOrders_le {D r z v : ℕ} (hv : v ≤ 2^z) (hD : D ≤ z) :
    gWith (HasBoundedRankSylowKernelOrders D r v) (2^r*v) ≤
      g (2^r)*(g v*2^(r^2*z+r*sylowRelatorBudget D z)) := by
  let A := HasBoundedSylowGeneratorRank D
  let B := 2^(r^2*z+r*sylowRelatorBudget D z)
  have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le A (2^r) v (g (2^r)*B) (by
    rintro Q hQ ⟨P, hd⟩
    apply gWith_by_kernel_le
    · rintro N N' E e ⟨S⟩
      exact ⟨changeKernel e S⟩
    · intro N hN
      simpa only [hN,hQ,B] using gWith_fixed_boundedRankSylowKernel_le N Q hN (hQ.trans_le hv) hD P hd)
  apply h.trans
  have hc : gWith A v ≤ g v := Set.ncard_le_ncard (Set.image_mono fun _ hx => hx.1) (classes_finite v)
  exact (Nat.mul_le_mul_right _ hc).trans_eq (by dsimp [B]; ring)

end Erdos1160

/-- info: 'Erdos1160.gWith_boundedRankSylowKernelOrders_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_boundedRankSylowKernelOrders_le

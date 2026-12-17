module

public import Erdos1160.RadicalFreeSimpleTypeCensus
public import Erdos1160.GeneratorTupleQuotientCover

import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.OddExtensionFibers
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# A classification-free count at a fixed ordered socle profile

Count groups by regular permutation and fixed outer subgroup tuples.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- Regular permutation images count the classes at an arbitrary factor order. -/
theorem gWith_le_regular_perm_tuples (A : FiniteGrp.{0} → Prop) (d : ℕ) :
    gWith A d ≤ d.factorial ^ d.primeFactorsList.length := by
  refine le_trans ?_ (gWith_of_embeds_perm_rank_le d d d.primeFactorsList.length)
  apply Higman.gWith_le_of_order_cover
  intro G hG _
  let e : G ≃ Fin d := (Finite.equivFin G).trans (finCongr hG)
  let f := MulAction.toPermHom G G
  have hf : Function.Injective f := MulAction.toPerm_injective
  exact ⟨⟨e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp hf⟩,
    by simpa only [← hG] using rank_le_prime_factor_length G⟩

/-- Charge each simple type by its order-specific count and the outer subgroup by tuples. -/
def socleTupleCostWith (T : ℕ → ℕ) {k : ℕ} (s : Fin k → ℕ) (d : ℕ) : ℕ :=
  (∏ i, T (s i)) *
    ((∏ i, s i ^ (s i).primeFactorsList.length) * k.factorial) ^
      (d / ∏ i, s i).primeFactorsList.length

/-- The regular permutation action supplies the unconditional default census. -/
def socleTupleCost {k : ℕ} (s : Fin k → ℕ) (d : ℕ) : ℕ :=
  socleTupleCostWith (fun r => r.factorial ^ r.primeFactorsList.length) s d

/-- The order of every outer group is bounded by arbitrary images of the generators. -/
private theorem card_outer_le_prime_factor_tuples (G : FiniteGrp.{0}) :
    Nat.card (OuterAutomorphismGroup G) ≤ (Nat.card G) ^ (Nat.card G).primeFactorsList.length := by
  let : Finite (MulAut G) :=
    Finite.of_injective (fun a : MulAut G => (a : G → G)) DFunLike.coe_injective
  exact (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (MulAut.conj (G := G)).range)).trans
    ((card_mulAut_le_card_pow_rank G).trans
      (Nat.pow_le_pow_right (Nat.card_pos (α := G)) (rank_le_prime_factor_length G)))

/-- A prescribed product of simple nonabelian socle factors satisfies the direct tuple count. -/
theorem gWith_product_socle_profile_le_tuple_cost_with {k d : ℕ} (s : Fin k → ℕ)
    (T : ℕ → ℕ) (hT : ∀ r, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) r ≤ T r) :
    gWith (HasProductSocleProfile (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s) d ≤
      socleTupleCostWith T s d := by
  classical
  let A (H : FiniteGrp.{0}) := IsSimpleGroup H ∧ ¬ IsMulCommutative H
  let C (i : Fin k) := classesWith A (s i)
  let : ∀ i, Finite (C i) := fun i => classesWith_finite A (s i)
  let : ∀ i, Fintype (C i) := fun i => Fintype.ofFinite (C i)
  have hrep (i : Fin k) (x : C i) :
      ∃ H : FiniteGrp.{0}, Nat.card H = s i ∧ A H ∧ cls H = x.val := by
    obtain ⟨H, ⟨hcard, hA⟩, hcls⟩ := x.property
    exact ⟨H, hcard, hA, hcls⟩
  let M (i : Fin k) (x : C i) := (hrep i x).choose
  let P (x : ∀ i, C i) := HasRadicalFreeSocleType (∀ i, M i (x i))
  let L := ((∏ i, s i ^ (s i).primeFactorsList.length) * k.factorial) ^
    (d / ∏ i, s i).primeFactorsList.length
  have hcover : gWith (HasProductSocleProfile A s) d ≤ ∑ x, gWith (P x) d := by
    apply gWith_le_sum_of_cover
    rintro G _ ⟨F, hF, hrad, ⟨e⟩⟩
    let x (i : Fin k) : C i := ⟨cls (F i), F i, hF i, rfl⟩
    have he (i : Fin k) : Nonempty (F i ≃* M i (x i)) :=
      (cls_eq_iff _ _).mp (hrep i (x i)).choose_spec.2.2.symm
    exact ⟨x, hrad, ⟨e.trans (MulEquiv.piCongrRight fun i => (he i).some)⟩⟩
  have hrow (x : ∀ i, C i) : gWith (P x) d ≤ L := by
    let F (i : Fin k) : Type := M i (x i)
    have hA (i : Fin k) : A (M i (x i)) := (hrep i (x i)).choose_spec.2.1
    let : ∀ i, IsSimpleGroup (F i) := fun i => (hA i).1
    have hsize (i : Fin k) : Nat.card (F i) = s i := (hrep i (x i)).choose_spec.1
    have hD : Nat.card (∀ i, F i) = ∏ i, s i := by
      rw [Nat.card_pi]
      exact prod_congr rfl fun i _ => hsize i
    have hB (i : Fin k) : Nat.card (OuterAutomorphismGroup (F i)) ≤
        s i ^ (s i).primeFactorsList.length := by
      simpa only [← hsize i] using card_outer_le_prime_factor_tuples (M i (x i))
    have hpos : 0 < (∏ i, Nat.card (OuterAutomorphismGroup (F i))) * (Nat.card (Fin k)).factorial :=
      Nat.mul_pos (prod_pos fun _ _ => Nat.card_pos) (Nat.factorial_pos _)
    have hX := Nat.le_of_dvd hpos (card_outer_pi_dvd_prod_mul_factorial F fun i => (hA i).2)
    rw [Nat.card_fin] at hX
    have hX' := hX.trans (Nat.mul_le_mul_right k.factorial (prod_le_prod fun i _ => hB i))
    have h := gWith_radical_free_of_socle_le_outer_prime_factor_tuples (∀ i, F i) d
    rw [hD] at h
    exact h.trans (Nat.pow_le_pow_left hX' _)
  calc
    _ ≤ ∑ x, gWith (P x) d := hcover
    _ ≤ ∑ _ : (∀ i, C i), L := sum_le_sum fun x _ => hrow x
    _ = (∏ i, gWith A (s i)) * L := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card, Nat.card_pi]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right L (prod_le_prod fun i _ => hT (s i))

/-- The regular action gives this fixed profile bound without any census assumptions. -/
theorem gWith_product_socle_profile_le_tuple_cost {k d : ℕ} (s : Fin k → ℕ) :
    gWith (HasProductSocleProfile (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s) d ≤
      socleTupleCost s d :=
  gWith_product_socle_profile_le_tuple_cost_with s _ (gWith_le_regular_perm_tuples _)

end Erdos1160

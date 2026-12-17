module

public import Erdos1160.BinaryPermutationSylowCensus
public import Erdos1160.MarkedOvergroupIndexCount
public import Erdos1160.BinaryCoreFreeQuotientCount
import Erdos1160.RelativeBinaryCoreCount

/-! # Counting canonical core-free quotients with the binary Sylow model fixed -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The marked binary group maps onto a Sylow subgroup with trivial core. -/
def HasCoreFreeBinarySylowImage (A : Type*) [Group A] (D : FiniteGrp.{0}) : Prop :=
  ∃ P : Sylow 2 D, P.normalCore = ⊥ ∧ ∃ f : A →* P, Function.Surjective f

/-- Prescribing a marked Sylow group removes a full factorial from each binary generator. -/
theorem gWith_core_free_binary_sylow_image_le (A : FiniteGrp.{0}) {a u q : ℕ}
    (hA : Nat.card A = 2 ^ a) (hq : Odd q) :
    gWith (HasCoreFreeBinarySylowImage A) (2 ^ u * q) ≤
      2 ^ (a * q) * q.factorial ^ q.primeFactorsList.length := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B := Equiv.Perm (Fin q)
  let S : Sylow 2 B := default
  obtain ⟨hfin, hsize, hrep⟩ := binary_permutation_sylow_atlas hA S
  let : Finite (A →* S) := hfin
  let : Fintype (A →* S) := Fintype.ofFinite _
  let T (ψ : A →* S) := (S.toSubgroup.subtype.comp ψ).range
  let I (ψ : A →* S) := {X : Subgroup B // T ψ ≤ X ∧ (T ψ).relIndex X = q}
  let model (z : Σ ψ : A →* S, I ψ) := cls (FiniteGrp.of z.2.val)
  have hcover : classesWith (HasCoreFreeBinarySylowImage A) (2 ^ u * q) ⊆ Set.range model := by
    rintro _ ⟨D, ⟨hD, P, hcore, f, hsurj⟩, rfl⟩
    have hidx := (sylow_card_index_of_card_eq_prime_pow_mul P hD hq.not_two_dvd_nat).2
    let h := MulAction.toPermHom D (D ⧸ P.toSubgroup)
    let b := (Finite.equivFin (D ⧸ P.toSubgroup)).trans (finCongr (P.toSubgroup.index_eq_card.symm.trans hidx))
    let j : D →* B := b.permCongrHom.toMonoidHom.comp h
    have hj : Function.Injective j := b.permCongrHom.injective.comp
      ((MonoidHom.ker_eq_bot_iff h).mp (P.toSubgroup.normalCore_eq_ker.symm.trans hcore))
    let z := (j.comp P.toSubgroup.subtype).comp f
    obtain ⟨ψ, e, he⟩ := hrep z
    let j' := (MulAut.conj e).toMonoidHom.comp j
    have h' : Function.Injective j' := (MulAut.conj e).injective.comp hj
    have hT : T ψ = P.toSubgroup.map j' := by
      have heq : S.toSubgroup.subtype.comp ψ = (j'.comp P.toSubgroup.subtype).comp f := by
        apply MonoidHom.ext
        intro x
        apply Equiv.ext
        intro y
        have hh := he x (e.symm y)
        simpa [j', z, MulAut.conj_apply, Equiv.Perm.mul_apply] using hh.symm
      change (S.toSubgroup.subtype.comp ψ).range = _
      rw [heq, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hsurj, Subgroup.map_top,
        MonoidHom.range_comp, Subgroup.range_subtype]
    have hle : T ψ ≤ j'.range := hT ▸ Subgroup.map_le_range _ _
    have hi : (T ψ).relIndex j'.range = q := by
      rw [hT, ← Subgroup.map_top, Subgroup.relIndex_map_map_of_injective _ _ h',
        Subgroup.relIndex_top_right, hidx]
    exact ⟨⟨ψ, j'.range, hle, hi⟩, (cls_eq_iff _ _).2 ⟨(MonoidHom.ofInjective h').symm⟩⟩
  have hmodel := (Set.ncard_le_ncard hcover (Set.finite_range model)).trans
    (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := model)))
  apply hmodel.trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : A →* S, q.factorial ^ q.primeFactorsList.length := by
      apply sum_le_sum
      intro ψ _
      simpa only [B, Nat.card_perm, Nat.card_fin] using card_overgroups_of_relIndex_le (T ψ) hq.pos.ne'
    _ = Nat.card (A →* S) * q.factorial ^ q.primeFactorsList.length := by
      rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _ hsize

end Erdos1160

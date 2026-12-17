module

public import Erdos1160.CrossSylowAction
import all Erdos1160.RepeatedPrimeCycleNormalizer
import Mathlib.GroupTheory.Perm.Option

public section

open Equiv Subgroup

namespace Erdos1160

/-- A prime subgroup acts freely on the cosets of a subgroup of coprime order. -/
theorem two_mul_normalizer_dvd_of_free_cosets {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p k : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p) (hk : 1 < k)
    (hG : 2 < Nat.card G) (K : Subgroup G) (hK : K ≠ ⊤) (hd : K.index = k * p)
    (hfree : ¬ p ∣ Nat.card K) :
    Nat.card (normalizer (P : Set G)) * 2 ∣ p ^ k * k.factorial * (p - 1) := by
  classical
  let X := G ⧸ K
  let : Fintype X := Fintype.ofFinite X
  let u := MulAction.toPermHom G X
  have hu : Function.Injective u := by
    apply (MonoidHom.ker_eq_bot_iff u).mp
    rw [← K.normalCore_eq_ker]
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore).resolve_right
      (fun he => hK (top_le_iff.mp (he ▸ K.normalCore_le)))
  let f : G →* Perm (Option X) := {
    toFun := fun g => (u g).optionCongr
    map_one' := by simp
    map_mul' := by intro a b; ext (_ | i) <;> simp [Perm.mul_apply] }
  have hf : Function.Injective f := fun _ _ h => hu (Equiv.optionCongr_injective h)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hP])
  have hz' : orderOf (z : G) = p := (Subgroup.orderOf_coe z).trans hz
  have hzp : zpowers (z : G) = P.toSubgroup := eq_of_le_of_card_ge
    (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers, hz', hP])
  let s := f z
  have hord : orderOf s = p := (orderOf_injective f hf _).trans hz'
  have hone : Function.fixedPoints s = {none} := by
    ext a
    cases a with
    | none => simp [s, f, Function.fixedPoints, Function.IsFixedPt]
    | some i =>
      change (some ((z : G) • i) = some i) ↔ _
      simp only [Option.some.injEq, Set.mem_singleton_iff, reduceCtorEq, iff_false]
      intro he
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective i
      have he' := he.symm
      change (QuotientGroup.mk g : X) = QuotientGroup.mk ((z : G) * g) at he'
      have hmem : MulAut.conj g⁻¹ (z : G) ∈ K := by
        simpa only [MulAut.conj_apply, inv_inv, mul_assoc] using QuotientGroup.eq.mp he'
      apply hfree
      have hord : orderOf (MulAut.conj g⁻¹ (z : G)) = p :=
        (orderOf_injective (MulAut.conj g⁻¹).toMonoidHom (MulAut.conj g⁻¹).injective _).trans hz'
      exact hord ▸ K.orderOf_dvd_natCard hmem
  let H := normalizer (P : Set G)
  let C := zpowers s
  let N := normalizer (C : Set (Perm (Option X)))
  have hmap : P.toSubgroup.map f = C := (congrArg (Subgroup.map f) hzp.symm).trans (MonoidHom.map_zpowers f _)
  have hsub : H.map f ≤ N := by
    change H.map f ≤ normalizer (C : Set (Perm (Option X)))
    rw [← hmap]
    exact Subgroup.le_normalizer_map f
  let S := H.map f
  let v := Perm.sign.comp N.subtype
  have hle : S.subgroupOf N ≤ v.ker := by
    intro y hy
    obtain ⟨x, _, he⟩ := (show (y : Perm (Option X)) ∈ S from hy)
    apply MonoidHom.mem_ker.mpr
    change Perm.sign (y : Perm (Option X)) = 1
    rw [← he]
    exact sign_eq_one_of_simple_of_two_lt_card hG f x
  have hdiv := Subgroup.card_dvd_of_le hle
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsub).toEquiv,
    show Nat.card S = Nat.card H from Subgroup.card_map_of_injective hf] at hdiv
  exact (Nat.mul_dvd_mul hdiv (dvd_refl 2)).trans (repeated_prime_cycles_normalizer s hord hk
    (by rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← K.index_eq_card, hd]) (by rw [hone]; simp))

end Erdos1160

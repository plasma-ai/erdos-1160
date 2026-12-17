module

public import Erdos1160.NormalPrime
public import Erdos1160.NormalizerSylowTwo
import Erdos1160.NormalAbelianHallCount
import Erdos1160.PSubgroupLift

/-!
# Extensions with a cyclic quotient of order two

A binary lift of the nonidentity quotient element acts on the kernel
through a chosen Sylow two-subgroup of its automorphism group. The lift
action and its square in the kernel determine the extension group.
-/

@[expose] public section

namespace Erdos1160

private theorem exists_cyclicTwo_lift_in_sylow {L E : Type}
    [Group L] [Finite L] [Group E] [Finite E]
    (P : Sylow 2 (MulAut L)) (S : GroupExtension L E (CyclicPrime 2))
    (hQ : Nat.card (CyclicPrime 2) = 2) (q : CyclicPrime 2) :
    ∃ (T : GroupExtension L E (CyclicPrime 2)) (z : E),
      T.rightHom z = q ∧ T.conjAct z ∈ P.toSubgroup := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut L) :=
    Finite.of_injective (fun a : MulAut L => (a : L → L)) DFunLike.coe_injective
  have hQtwo : IsPGroup 2 (CyclicPrime 2) := IsPGroup.of_card (n := 1) (hQ.trans (pow_one 2).symm)
  obtain ⟨K, hK, hmap⟩ := exists_pSubgroup_map_eq_of_surjective
    S.rightHom S.rightHom_surjective ⊤ (hQtwo.to_subgroup ⊤)
  have hqmap : q ∈ K.map S.rightHom := by
    rw [hmap]
    exact Subgroup.mem_top q
  obtain ⟨z, hz, hzp⟩ := Subgroup.mem_map.mp hqmap
  obtain ⟨ψ, e, he⟩ := exists_conj_hom_into_sylow hK P (S.conjAct.comp K.subtype)
  refine ⟨changeKernel e⁻¹ S, z, hzp, ?_⟩
  rw [conjAct_changeKernel_eq, inv_inv]
  have h := DFunLike.congr_fun he (⟨z, hz⟩ : K)
  change (ψ ⟨z, hz⟩ : MulAut L) = e * S.conjAct z * e⁻¹ at h
  exact h ▸ (ψ ⟨z, hz⟩).property

/-- For a fixed kernel, one binary automorphism and one kernel element
bound the number of extension classes with quotient of order two. -/
theorem gWith_cyclicTwo_fixed_kernel_le (L : Type) [Group L] [Finite L]
    (P : Sylow 2 (MulAut L)) :
    gWith (fun E => Nonempty (GroupExtension L E (CyclicPrime 2))) (2 * Nat.card L) ≤
      Nat.card P * Nat.card L := by
  classical
  let : Finite (MulAut L) :=
    Finite.of_injective (fun a : MulAut L => (a : L → L)) DFunLike.coe_injective
  have hQ : Nat.card (CyclicPrime 2) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let D := {q : CyclicPrime 2 // q ≠ 1}
  have hD : Nat.card D = 1 := by
    let : Fintype (CyclicPrime 2) := Fintype.ofFinite _
    calc
      Nat.card D = Nat.card (CyclicPrime 2) - 1 := by
        dsimp [D]
        simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      _ = 1 := by rw [hQ]
  let : Subsingleton D := (Nat.card_eq_one_iff_unique.mp hD).1
  obtain ⟨q⟩ := (Nat.card_eq_one_iff_unique.mp hD).2
  have hq (a : CyclicPrime 2) (ha : a ≠ 1) : a = q.val :=
    congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : D) q)
  let X := classesWith (fun E => Nonempty (GroupExtension L E (CyclicPrime 2)))
    (2 * Nat.card L)
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (T : GroupExtension L E (CyclicPrime 2)) (z : E),
      T.rightHom z = q.val ∧ T.conjAct z ∈ P.toSubgroup ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, ⟨S⟩⟩, hx⟩ := x.property
    obtain ⟨T, z, hz, hP⟩ := exists_cyclicTwo_lift_in_sylow P S hQ q.val
    exact ⟨E, T, z, hz, hP, hx⟩
  choose E T z h using hrep
  let s (x : X) : (T x).Section :=
    { toFun := fun a => if a = 1 then 1 else z x
      rightInverse_rightHom := by
        intro a
        change (T x).rightHom (if a = 1 then 1 else z x) = a
        by_cases ha : a = 1
        · simp [ha]
        · rw [ite_eq_right ha, hq a ha]
          exact (h x).1 }
  have hs (x : X) : s x 1 = 1 := by simp [s]
  have hsq (x : X) : s x q.val = z x := by simp [s, q.property]
  let code (x : X) : P × L :=
    (⟨(T x).conjAct (s x q.val), by simpa only [hsq] using (h x).2.1⟩, (s x).factorSet q.val q.val)
  have hinj : Function.Injective code := by
    intro x y hxy
    have he := GroupExtension.Section.mulEquiv_of_same_data (s x) (s y) (hs x) (hs y)
      (fun a ha => by
        rw [hq a ha]
        exact congrArg (fun c : P × L => (c.1 : MulAut L)) hxy)
      (fun a b ha hb => by
        rw [hq a ha, hq b hb]
        exact congrArg Prod.snd hxy)
    exact Subtype.ext ((h x).2.2.symm.trans (((cls_eq_iff _ _).2 he).trans (h y).2.2))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (P × L) := Nat.card_le_card_of_injective code hinj
    _ = _ := Nat.card_prod _ _

end Erdos1160

/-- info: 'Erdos1160.gWith_cyclicTwo_fixed_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_cyclicTwo_fixed_kernel_le

module

public import Erdos1160.ClassTwoKernelRankCount
public import Erdos1160.RankKernelCount

import all Erdos1160.RankKernelCount
import all Erdos1160.RankTwoGroup

@[expose] public section

open CategoryTheory Finset Subgroup
open scoped commutatorElement

namespace Erdos1160

open Higman

private theorem centralElementarySquares_thirdLayer_eq_bot {G : Type*} [Group G]
    (hG : HasCentralElementarySquares G) :
    exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) = ⊥ := by
  let N := closure (Set.range fun g : G => g ^ 2)
  let : N.Normal := normal_of_le_center hG.1
  let q := QuotientGroup.mk' N
  have hs (x : G) : q x ^ 2 = 1 := by
    rw [← map_pow]
    change x ^ 2 ∈ q.ker
    rw [QuotientGroup.ker_mk']
    exact subset_closure ⟨x, rfl⟩
  have hi (x : G) : (q x)⁻¹ = q x := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hs x)
  have hc (x y : G) : Commute (q x) (q y) := by
    show q x * q y = q y * q x
    rw [← map_mul, ← hi (x * y), map_mul, mul_inv_rev, hi x, hi y]
  have hR : exponentTwoLayer (⊤ : Subgroup G) ≤ N := by
    rw [← QuotientGroup.ker_mk' N]
    exact exponentTwoLayer_top_le_ker q hc hs
  refine le_bot_iff.mp (sup_le ?_ ?_)
  · apply commutator_le.mpr
    intro x hx y _
    exact mem_bot.mpr ((commutatorElement_eq_one_iff_mul_comm).2 (mem_center_iff.mp (hG.1 (hR hx)) y).symm)
  · apply normalClosure_le_normal
    rintro _ ⟨x, hx, rfl⟩
    exact mem_bot.mpr (congrArg Subtype.val (hG.2 ⟨x, hR hx⟩))

private theorem centralElementarySquares_thirdLayer_quotient (G : Type*) [Group G] :
    HasCentralElementarySquares (G ⧸ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let q := QuotientGroup.mk' (exponentTwoLayer R)
  have hs : closure (Set.range fun z : G ⧸ exponentTwoLayer R => z ^ 2) ≤ R.map q := by
    apply (closure_le (R.map q)).mpr
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (exponentTwoLayer R) z
    change q x ^ 2 ∈ R.map q
    rw [← map_pow]
    exact mem_map_of_mem q (square_mem_exponentTwoLayer (mem_top x))
  exact ⟨hs.trans (exponentTwoLayer_quotient_central R),
    fun z => Subtype.ext (exponentTwoLayer_quotient_square R (hs z.property))⟩

private theorem lift_surjective_of_ker_le_frattini {G H : Type*} [Group G] [Group H] [Finite G]
    {d : ℕ} (q : G →* H) (hq : q.ker ≤ frattini G)
    (f : FreeGroup (Fin d) →* H) (hf : Function.Surjective f) (hs : Function.Surjective q) :
    ∃ F : FreeGroup (Fin d) →* G, Function.Surjective F ∧ q.comp F = f := by
  let x (i : Fin d) := (hs (f (FreeGroup.of i))).choose
  have hx (i : Fin d) : q (x i) = f (FreeGroup.of i) := (hs (f (FreeGroup.of i))).choose_spec
  let F := FreeGroup.lift x
  have hF : q.comp F = f := by
    ext i
    simpa [F] using hx i
  have hmap : F.range.map q = ⊤ := by
    rw [← MonoidHom.range_comp, hF, MonoidHom.range_eq_top.mpr hf]
  have hsup := congrArg (comap q) hmap
  rw [comap_map_eq, comap_top] at hsup
  have hgen : F.range = ⊤ := frattini_nongenerating (top_unique (hsup ▸ sup_le_sup_left hq _))
  exact ⟨F, MonoidHom.range_eq_top.mp hgen, hF⟩

/-- Use one marked first quotient for each isomorphism class and count only the deeper
relations for that quotient. Every generating tuple of the quotient lifts to one of
the whole group because the third layer is contained in the Frattini subgroup. -/
theorem rank_two_group_classes_profile_le_classTwo_quotient (d k s : ℕ) :
    gWith (fun G => Group.rank G = d ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s)
      (2 ^ (d + k + s)) ≤
    classTwoKernelRankBound d k *
      (4 ^ s * 2 ^ (((d + 1).choose 2 + d * k) * s + d * (s ^ 2 - s) / 2)) := by
  classical
  let F := FreeGroup (Fin d)
  let R := exponentTwoLayer (⊤ : Subgroup F)
  let X := classesWith (fun Q => HasCentralElementarySquares Q ∧ Group.rank Q = d) (2 ^ (d + k))
  let : Fintype X := (classesWith_finite _ _).fintype
  let Q (x : X) : FiniteGrp.{0} := x.property.choose
  have hQ (x : X) : Nat.card (Q x) = 2 ^ (d + k) := x.property.choose_spec.1.1
  have hcs (x : X) : HasCentralElementarySquares (Q x) := x.property.choose_spec.1.2.1
  have hrank (x : X) : Group.rank (Q x) = d := x.property.choose_spec.1.2.2
  have hcls (x : X) : cls (Q x) = x.val := x.property.choose_spec.2
  choose f hf hMR hrel using fun x : X => exists_rank_presentation d k (Q x) (hQ x) (hrank x)
  let M (x : X) := (f x).ker
  have hM (x : X) : (M x).index = 2 ^ (d + k) := by
    change (f x).ker.index = _
    rw [index_ker, MonoidHom.range_eq_top.mpr (hf x), Nat.card_congr Subgroup.topEquiv.toEquiv, hQ]
  let A (x : X) := {N : Subgroup F // N.Normal ∧ N ≤ M x ∧ N.relIndex (M x) = 2 ^ s}
  let (x : X) : Finite (A x) := finite_exponentTwoNormalKernels (M x) (hM x) s
  let code (y : Σ x : X, A x) := by
    let : y.2.1.Normal := y.2.2.1
    have hindex : y.2.1.index = 2 ^ (d + k + s) := by
      rw [← relIndex_mul_index y.2.2.2.1, y.2.2.2.2, hM, ← pow_add, add_comm s]
    let : Finite (F ⧸ y.2.1) := Nat.finite_of_card_ne_zero (by
      change y.2.1.index ≠ 0
      rw [hindex]
      positivity)
    exact cls (FiniteGrp.of (F ⧸ y.2.1))
  have hcover : classesWith (fun G => Group.rank G = d ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s)
      (2 ^ (d + k + s)) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hr, hs⟩, rfl⟩
    let U := exponentTwoLayer (⊤ : Subgroup G)
    let T := exponentTwoLayer U
    have hT : Nat.card T = 2 ^ s := hs
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hP : IsPGroup 2 G := IsPGroup.of_card hG
    have ht : T ≤ frattini G := (exponentTwoLayer_le U).trans (exponentTwoLayer_top_le_frattini hP)
    have hquot : Nat.card (G ⧸ T) = 2 ^ (d + k) := by
      have hi := T.index_mul_card
      rw [index_eq_card, hT, hG, pow_add] at hi
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) hi
    have hqr := (rank_eq_rank_quotient_of_le_frattini T ht).symm.trans hr
    let Q' := FiniteGrp.of (G ⧸ T)
    let x : X := ⟨cls Q', Q', ⟨hquot, centralElementarySquares_thirdLayer_quotient G, hqr⟩, rfl⟩
    obtain ⟨e₀⟩ := (cls_eq_iff Q' (Q x)).mp (hcls x).symm
    let e : (G ⧸ T) ≃* Q x := e₀
    let q := e.toMonoidHom.comp (QuotientGroup.mk' T)
    have hq : q.ker = T := by
      change (e.toMonoidHom.comp (QuotientGroup.mk' T)).ker = T
      rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
    obtain ⟨f', hf', heq⟩ :=
      lift_surjective_of_ker_le_frattini q (hq.symm ▸ ht) (f x) (hf x)
        (e.surjective.comp (QuotientGroup.mk'_surjective T))
    have hM' : M x = T.comap f' := by
      change (f x).ker = T.comap f'
      rw [← heq, ← hq]
      rfl
    have hle : f'.ker ≤ M x := by
      rw [hM']
      intro a ha
      change f' a ∈ T
      rw [show f' a = 1 from ha]
      exact T.one_mem
    have hm : f'.ker.relIndex (M x) = 2 ^ s := by
      rw [relIndex_ker, hM', map_comap_eq_self_of_surjective hf', hT]
    exact ⟨⟨x, ⟨f'.ker, inferInstance, hle, hm⟩⟩,
      (cls_eq_iff _ _).2 ⟨QuotientGroup.quotientKerEquivOfSurjective f' hf'⟩⟩
  let x : Fin d → F := FreeGroup.of
  have hx : closure (Set.range x) = ⊤ := FreeGroup.closure_range_of (Fin d)
  have hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ (d + 1).choose 2 := by
    simpa only [Nat.card_fin] using exponentTwoLayerInitial_finrank_le x hx
  let B := 4 ^ s * 2 ^ (((d + 1).choose 2 + d * k) * s + d * (s ^ 2 - s) / 2)
  have hA (y : X) : Nat.card (A y) ≤ B := by
    let : (M y).FiniteIndex := ⟨hM y ▸ (Nat.two_pow_pos (d + k)).ne'⟩
    have hbelow : exponentTwoLayer R ≤ M y := by
      have hmap : (exponentTwoLayer R).map (f y) = ⊥ := by
        rw [exponentTwoLayer_map R (f y) (hf y)]
        change exponentTwoLayer ((exponentTwoLayer ⊤).map (f y)) = ⊥
        rw [exponentTwoLayer_map ⊤ (f y) (hf y), map_top_of_surjective (f y) (hf y)]
        exact centralElementarySquares_thirdLayer_eq_bot (hcs y)
      intro a ha
      exact mem_bot.mp (hmap ▸ mem_map_of_mem (f y) ha)
    have hstep := exponentTwoLayer_finrank_le_of_finiteIndex x (hMR y) hbelow le_rfl hx (hrel y)
    have hMmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (M y)) ≤ (d + 1).choose 2 + d * k := by
      rw [Nat.card_fin, mul_comm k d] at hstep
      exact hstep.trans (Nat.add_le_add_right hmu _)
    simpa only [Nat.card_fin] using
      card_exponentTwoNormalKernels_le x hx (M y) (hMR y) (hM y) _ hMmu s
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card (Σ x : X, A x) := by
      rw [← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le
    _ = ∑ x : X, Nat.card (A x) := Nat.card_sigma
    _ ≤ ∑ _ : X, B := Finset.sum_le_sum fun x _ => hA x
    _ = gWith (fun Q => HasCentralElementarySquares Q ∧ Group.rank Q = d) (2 ^ (d + k)) * B := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (central_elementary_square_count_rank_le d k)

end Erdos1160

/-- info: 'Erdos1160.rank_two_group_classes_profile_le_classTwo_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_group_classes_profile_le_classTwo_quotient

module

public import Erdos1160.FrattiniCoordinates

/-!
# Frattini subgroups of binary quotients
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

/-- In a finite 2-group, the subgroup of squares and commutators is
the Frattini subgroup. -/
theorem exponentTwoLayer_top_eq_frattini (hG : IsPGroup 2 G) :
    exponentTwoLayer (⊤ : Subgroup G) = frattini G := by
  obtain ⟨e⟩ := frattini_binary_coordinates hG
  let f := e.toMonoidHom.comp (QuotientGroup.mk' (frattini G))
  have hfker : f.ker = frattini G := by
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hsq (x : G) : f x ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    change 2 • (f x).toAdd = 0
    ext i
    change 2 • (f x).toAdd i = 0
    rw [two_nsmul, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hle : exponentTwoLayer (⊤ : Subgroup G) ≤ frattini G :=
    hfker ▸ exponentTwoLayer_top_le_ker f (fun x y => mul_comm (f x) (f y)) hsq
  apply Subgroup.eq_of_index_dvd_index hle
  rw [index_exponentTwoLayer_top_of_isPGroup hG, (frattini G).index_eq_card,
    card_frattini_quotient_two_pow_rank hG]

/-- A surjective homomorphism of finite 2-groups takes the Frattini
subgroup onto the Frattini subgroup. -/
theorem map_frattini_of_surjective_isPGroup_two (hG : IsPGroup 2 G)
    {H : Type*} [Group H] (f : G →* H) (hf : Function.Surjective f) :
    (frattini G).map f = frattini H := by
  let : Finite H := Finite.of_surjective f hf
  rw [← exponentTwoLayer_top_eq_frattini hG, exponentTwoLayer_map _ _ hf,
    Subgroup.map_top_of_surjective f hf, exponentTwoLayer_top_eq_frattini (hG.of_surjective f hf)]

/-- The Frattini subgroup of a quotient is the quotient of the original
Frattini subgroup by its intersection with the kernel. -/
noncomputable def frattiniQuotientImageMulEquiv (hG : IsPGroup 2 G)
    (N : Subgroup G) [N.Normal] :
    ((frattini G) ⧸ N.subgroupOf (frattini G)) ≃* frattini (G ⧸ N) := by
  let q := QuotientGroup.mk' N
  let f := q.subgroupMap (frattini G)
  have hk : f.ker = N.subgroupOf (frattini G) := by
    rw [Subgroup.ker_subgroupMap, QuotientGroup.ker_mk']
  exact (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    ((QuotientGroup.quotientKerEquivOfSurjective f (q.subgroupMap_surjective _)).trans
      (MulEquiv.subgroupCongr
        (map_frattini_of_surjective_isPGroup_two hG q (QuotientGroup.mk'_surjective N))))

/-- On quotienting by a normal subgroup of the Frattini subgroup,
the two Frattini quotients are naturally isomorphic. -/
noncomputable def quotientFrattiniMulEquivOfLe (hG : IsPGroup 2 G)
    (N : Subgroup G) [N.Normal] (hN : N ≤ frattini G) :
    ((G ⧸ N) ⧸ frattini (G ⧸ N)) ≃* (G ⧸ frattini G) := by
  let q := QuotientGroup.mk' N
  let : ((frattini G).map q).Normal :=
    Subgroup.Normal.map (inferInstance : (frattini G).Normal) q (QuotientGroup.mk'_surjective N)
  exact (QuotientGroup.quotientMulEquivOfEq
    (map_frattini_of_surjective_isPGroup_two hG q (QuotientGroup.mk'_surjective N)).symm).trans
      (QuotientGroup.quotientQuotientEquivQuotient N (frattini G) hN)

end Erdos1160

/-- info: 'Erdos1160.exponentTwoLayer_top_eq_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exponentTwoLayer_top_eq_frattini

/-- info: 'Erdos1160.frattiniQuotientImageMulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattiniQuotientImageMulEquiv

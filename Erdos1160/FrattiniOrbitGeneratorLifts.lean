module

public import Erdos1160.FrattiniFixedPointLifts

/-!
# Lifting generating orbits from the Frattini quotient

Select fixed lifts for fixed generators and arbitrary lifts for orbit seeds.
The selected lifts and their orbits map to generators of the quotient.
The Frattini non-generation theorem then shows that they generate the group.
-/

@[expose] public section

namespace Erdos1160

/-- Lift fixed generators and the seeds of generating orbits from the Frattini quotient. -/
theorem exists_frattini_orbit_generating_lifts {G B I : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (a : MulAut G) (ha : orderOf a = 3) (r : ℕ)
    (v : B → G ⧸ frattini G) (w : I → G ⧸ frattini G)
    (hv : ∀ i, frattiniQuotientMulAut G a (v i) = v i)
    (hgen : Subgroup.closure (Set.range v ∪ Set.range
      (fun i : Fin r × I => (frattiniQuotientMulAut G a ^ (i.1 : ℕ)) (w i.2))) = ⊤) :
    ∃ (f : B → G) (u : I → G),
      (∀ i, QuotientGroup.mk' (frattini G) (f i) = v i) ∧ (∀ i, a (f i) = f i) ∧
      (∀ i, QuotientGroup.mk' (frattini G) (u i) = w i) ∧
      Subgroup.closure (Set.range f ∪ Set.range
        (fun i : Fin r × I => (a ^ (i.1 : ℕ)) (u i.2))) = ⊤ := by
  classical
  let q := QuotientGroup.mk' (frattini G)
  choose f hqf hfa using fun i => exists_frattini_fixed_lift hG a ha (v i) (hv i)
  choose u hqu using fun i => QuotientGroup.mk'_surjective (frattini G) (w i)
  refine ⟨f, u, hqf, hfa, hqu, ?_⟩
  let liftOrbit (i : Fin r × I) := (a ^ (i.1 : ℕ)) (u i.2)
  let quotientOrbit (i : Fin r × I) := (frattiniQuotientMulAut G a ^ (i.1 : ℕ)) (w i.2)
  have hp : q ∘ liftOrbit = quotientOrbit := by
    funext i
    change QuotientGroup.mk ((a ^ (i.1 : ℕ)) (u i.2)) =
      (frattiniQuotientMulAut G a ^ (i.1 : ℕ)) (w i.2)
    rw [← frattiniQuotientMulAut_apply_mk, map_pow]
    exact congrArg (frattiniQuotientMulAut G a ^ (i.1 : ℕ)) (hqu i.2)
  have hf : q ∘ f = v := funext hqf
  have himage : q '' (Set.range f ∪ Set.range liftOrbit) = Set.range v ∪ Set.range quotientOrbit := by
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp, hp, hf]
  apply frattini_nongenerating
  change Subgroup.closure (Set.range f ∪ Set.range liftOrbit) ⊔ frattini G = ⊤
  rw [sup_comm, ← QuotientGroup.comap_map_mk' (frattini G), MonoidHom.map_closure, himage]
  change (Subgroup.closure (Set.range v ∪ Set.range quotientOrbit)).comap q = ⊤
  rw [show Subgroup.closure (Set.range v ∪ Set.range quotientOrbit) = ⊤ from hgen, Subgroup.comap_top]

end Erdos1160

/-- info: 'Erdos1160.exists_frattini_orbit_generating_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_frattini_orbit_generating_lifts

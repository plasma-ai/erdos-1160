module

public import Erdos1160.HigmanCyclicChartAttachmentBasics
public import Erdos1160.NoncentralThirdLayerFourStructure
public import Erdos1160.ExponentTwoLayerQuotientCoordinates
public import Erdos1160.ThirdLayerScalarRelations

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- The mixed commutator belongs to the third exponent-two layer. -/
def mixedCommutator {G : Type*} [Group G] (x : G) (y : SecondLayer G) : ThirdLayer G :=
  ⟨⁅x, (y : G)⁆, by
    rw [← commutatorElement_inv (y : G) x]
    exact (ThirdLayer G).inv_mem (mem_sup_left (commutator_mem_commutator y.property (mem_top x)))⟩

/-- The square of a second-layer element belongs to the third layer. -/
def lowerSquareElement {G : Type*} [Group G] (y : SecondLayer G) : ThirdLayer G :=
  ⟨(y : G) ^ 2, square_mem_exponentTwoLayer y.property⟩

/-- The fourth exponent-two layer. -/
abbrev FourthLayer (G : Type*) [Group G] := exponentTwoLayer (ThirdLayer G)

/-- The projected pairing and lower-square map satisfy the order-two
identities after quotienting by the fourth layer. -/
theorem exists_noncentralFour_projected_relations {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (hK : Nat.card (ThirdLayer G) = 4) (hnc : ¬ ThirdLayer G ≤ center G) :
    ∃ (p : ThirdLayer G →* Multiplicative (ZMod 2))
      (c : SecondSpace G →ₗ[ZMod 2] FirstSpace G →ₗ[ZMod 2] ZMod 2)
      (s : SecondSpace G →ₗ[ZMod 2] ZMod 2),
      (∀ u : ThirdLayer G, p u = 1 ↔ (u : G) ∈ FourthLayer G) ∧
      c ≠ 0 ∧
      (∀ (u : SecondLayer G) (x : G),
        c (secondClass u) (firstClass x) = (p (mixedCommutator x u)).toAdd) ∧
      (∀ u : SecondLayer G, s (secondClass u) = (p (lowerSquareElement u)).toAdd) ∧
      (∀ x y z : G, c (secondClass (secondCommutator y z)) (firstClass x) +
        c (secondClass (secondCommutator z x)) (firstClass y) +
        c (secondClass (secondCommutator x y)) (firstClass z) = 0) ∧
      (∀ x y : G,
        c (secondClass ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩) (firstClass y) =
          c (secondClass (secondCommutator x y)) (firstClass x) + s (secondClass (secondCommutator x y))) := by
  let R := SecondLayer G
  let K := ThirdLayer G
  let L := FourthLayer G
  let Q := G ⧸ L
  let f := QuotientGroup.mk' L
  have hf := QuotientGroup.mk'_surjective L
  have hfker : f.ker = L := QuotientGroup.ker_mk' L
  have hmapTop : (⊤ : Subgroup G).map f = ⊤ := map_top_of_surjective f hf
  have hmapR : R.map f = SecondLayer Q := by
    rw [show R = exponentTwoLayer (⊤ : Subgroup G) from rfl, exponentTwoLayer_map _ _ hf, hmapTop]
  have hmapK : K.map f = ThirdLayer Q := by
    rw [show K = exponentTwoLayer R from rfl, exponentTwoLayer_map _ _ hf, hmapR]
  have hLK : L ≤ K := exponentTwoLayer_le K
  have hLR : L ≤ R := hLK.trans (exponentTwoLayer_le R)
  obtain ⟨_, _, hKQ, hncent⟩ := noncentralThirdLayerOrderFour_quotient_structure hG hK hnc
  obtain ⟨v, hv⟩ := exists_exponentTwoLayerSpace_equiv_of_surjective f hf
    (⊤ : Subgroup G) (⊤ : Subgroup Q) hmapTop (by rw [hfker]; exact hLR)
  obtain ⟨w, hw⟩ := exists_exponentTwoLayerSpace_equiv_of_surjective f hf
    R (SecondLayer Q) hmapR (by rw [hfker]; exact hLK)
  let mR : R →* SecondLayer Q := (f.comp R.subtype).codRestrict _ fun u => hmapR ▸ mem_map_of_mem f u.property
  let mK : K →* ThirdLayer Q := (f.comp K.subtype).codRestrict _ fun u => hmapK ▸ mem_map_of_mem f u.property
  have hv' (x : G) : v (firstClass x) = firstClass (f x) := hv ⟨x, mem_top x⟩
  have hw' (u : R) : w (secondClass u) = secondClass (mR u) := hw u
  have hb (x y : G) : mR (secondCommutator x y) = secondCommutator (f x) (f y) := by
    apply Subtype.ext
    exact map_commutatorElement f x y
  have hsq (x : G) : mR ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩ =
      ⟨(f x) ^ 2, square_mem_exponentTwoLayer (mem_top (f x))⟩ := by
    apply Subtype.ext
    exact map_pow f x 2
  obtain ⟨e, c₀, s₀, hc₀, hs₀, hcent, hj, hmix⟩ := exists_thirdLayer_scalar_relations hKQ
  let p : K →* Multiplicative (ZMod 2) := e.toMonoidHom.comp mK
  let c : SecondSpace G →ₗ[ZMod 2] FirstSpace G →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.mk₂ _ (fun u x => c₀ (w u) (v x)) (fun a b x => by rw [map_add, map_add, LinearMap.add_apply])
      (fun a b x => by rw [map_smul, map_smul, LinearMap.smul_apply])
      (fun u x y => by rw [map_add, map_add]) (fun u a x => by rw [map_smul, map_smul])
  let s : SecondSpace G →ₗ[ZMod 2] ZMod 2 := s₀.comp w.toLinearMap
  have hc (u : SecondSpace G) (x : FirstSpace G) : c u x = c₀ (w u) (v x) := rfl
  have hs (u : SecondSpace G) : s u = s₀ (w u) := rfl
  refine ⟨p, c, s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    change e (mK u) = 1 ↔ _
    rw [← map_one e, e.injective.eq_iff]
    have he : mK u = 1 ↔ f (u : G) = 1 :=
      ⟨congrArg Subtype.val, fun h => Subtype.ext (show (mK u : Q) = ((1 : ThirdLayer Q) : Q) from h)⟩
    rw [he]
    change (u : G) ∈ f.ker ↔ _
    rw [hfker]
  · intro he
    apply hncent (hcent.mp ?_)
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro x
    obtain ⟨u, rfl⟩ := w.surjective u
    obtain ⟨x, rfl⟩ := v.surjective x
    change c u x = 0
    rw [he, LinearMap.zero_apply, LinearMap.zero_apply]
  · intro u x
    rw [hc, hv', hw']
    have he := hc₀ (mR u) (f x)
    have h_inv (b : Multiplicative (ZMod 2)) : b⁻¹ = b := by
      have ht : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
      have hb : b ^ 2 = 1 := (congrArg (fun i : ℕ => b ^ i) ht).symm.trans pow_card_eq_one'
      exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hb)
    change c₀ (secondClass (mR u)) (firstClass (f x)) = (e (mK (mixedCommutator x u))).toAdd
    apply Multiplicative.ofAdd.injective
    apply e.symm.injective
    rw [ofAdd_toAdd, e.symm_apply_apply]
    apply Subtype.ext
    change _ = f ⁅x, (u : G)⁆
    rw [map_commutatorElement, ← commutatorElement_inv (f (u : G)) (f x)]
    change _ = (⁅(mR u : Q), f x⁆)⁻¹
    rw [← he, ← Subgroup.coe_inv, ← map_inv e.symm, h_inv]
    rfl
  · intro u
    rw [hs, hw']
    have he := hs₀ (mR u)
    change s₀ (secondClass (mR u)) = (e (mK (lowerSquareElement u))).toAdd
    apply Multiplicative.ofAdd.injective
    apply e.symm.injective
    rw [ofAdd_toAdd, e.symm_apply_apply]
    apply Subtype.ext
    change _ = f ((u : G)^2)
    rw [map_pow]
    exact he
  · intro x y z
    simp only [hc, hv', hw', hb]
    exact hj (f x) (f y) (f z)
  · intro x y
    simp only [hc, hs, hv', hw', hb, hsq]
    exact hmix (f x) (f y)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_noncentralFour_projected_relations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_noncentralFour_projected_relations

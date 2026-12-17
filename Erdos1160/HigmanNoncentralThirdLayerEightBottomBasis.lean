module

public import Erdos1160.NoncentralThirdLayerFullActionPairing
public import Erdos1160.HigmanTriangularWordPresentation

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

/-- Choose the central involution and two lifts of the bottom quotient basis.
Their three-bit words give exactly the elements of the third layer. -/
theorem exists_orderEight_bottom_word_basis {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 8)
    (hL : Nat.card (exponentTwoLayer K) = 2)
    (e : exponentTwoLayer K ≃* Multiplicative (ZMod 2))
    (v : ExponentTwoLayerSpace K ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)) :
    let L := exponentTwoLayer K
    let q : K →* Multiplicative (Fin 2 → ZMod 2) :=
      v.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp (QuotientGroup.mk' (L.subgroupOf K))
    ∃ (z : Fin 3 → K) (l : L),
      ((z 0 : K) : G) = (l : G) ∧ e l = Multiplicative.ofAdd 1 ∧
      Function.Bijective (bitWord z) ∧
      (∀ i : Fin 2, q (z i.succ) = Multiplicative.ofAdd (Pi.single i 1)) ∧
      (∀ (u : Fin 3 → ZMod 2), (q (bitWord z u)).toAdd = Fin.tail u) ∧
      ∀ g ∈ L, ∃ b : ZMod 2, g = (z 0 : G) ^ b.val := by
  dsimp only
  let L := exponentTwoLayer K
  let l := e.symm (Multiplicative.ofAdd 1)
  let lK : K := ⟨l, (exponentTwoLayer_le K) l.property⟩
  let p := QuotientGroup.mk' (L.subgroupOf K)
  let q : K →* Multiplicative (Fin 2 → ZMod 2) := v.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp p
  have hqker (a : K) : q a = 1 ↔ (a : G) ∈ L := by
    change v (Additive.ofMul (p a)) = 0 ↔ (a : G) ∈ L
    rw [← v.map_zero, v.injective.eq_iff]
    change a ∈ (QuotientGroup.mk' (L.subgroupOf K)).ker ↔ _
    rw [QuotientGroup.ker_mk']
    rfl
  have hq0 : q lK = 1 := (hqker lK).mpr l.property
  have hqsurj : Function.Surjective q := by
    intro a
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (L.subgroupOf K) (v.symm a.toAdd).toMul
    refine ⟨b, Multiplicative.toAdd.injective ?_⟩
    change v (Additive.ofMul (p b)) = a.toAdd
    rw [hb, ofMul_toMul, v.apply_symm_apply]
  choose y hy using fun j : Fin 2 => hqsurj (Multiplicative.ofAdd (Pi.single j 1))
  let z : Fin 3 → K := Fin.cons lK y
  have hzproj (u : Fin 3 → ZMod 2) : q (bitWord z u) = Multiplicative.ofAdd (Fin.tail u) := by
    rw [bitWord, map_mul, map_pow]
    change q (bitWord y (Fin.tail u)) * (q lK) ^ (u 0).val = _
    rw [hq0, one_pow, mul_one, map_bitWord_coordinates q y hy]
  have hLword (g : L) : ∃ b : ZMod 2, (g : G) = (l : G) ^ b.val := by
    have hne : l ≠ 1 := by
      intro h
      have h1 := congrArg e h
      change e (e.symm (Multiplicative.ofAdd 1)) = e 1 at h1
      rw [e.apply_symm_apply, e.map_one] at h1
      exact one_ne_zero (congrArg Multiplicative.toAdd h1)
    obtain ⟨_, _, hu⟩ := (Nat.card_eq_two_iff' (1 : L)).mp hL
    by_cases hg : g = 1
    · have h : (g : G) = 1 := congrArg (fun x : L => (x : G)) hg
      exact ⟨0, by simpa only [ZMod.val_zero, pow_zero] using h⟩
    · have he : (g : G) = l := congrArg (fun x : L => (x : G)) ((hu g hg).trans (hu l hne).symm)
      exact ⟨1, by simpa only [show (1 : ZMod 2).val = 1 by decide, pow_one] using he⟩
  have hsurj : Function.Surjective (bitWord z) := by
    intro g
    let u := (q g).toAdd
    let t := (bitWord y u)⁻¹ * g
    have ht : (t : G) ∈ L := (hqker t).mp (by
      change q ((bitWord y u)⁻¹ * g) = 1
      rw [map_mul, map_inv, map_bitWord_coordinates q y hy,
        show Multiplicative.ofAdd u = q g from rfl, inv_mul_cancel])
    obtain ⟨a, ha⟩ := hLword ⟨t, ht⟩
    refine ⟨Fin.cons a u, ?_⟩
    have haK : t = lK ^ a.val := Subtype.ext ha
    rw [bitWord]
    change bitWord y u * lK ^ a.val = g
    rw [← haK]
    exact mul_inv_cancel_left _ _
  have hc : Nat.card (Fin 3 → ZMod 2) ≤ Nat.card K := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, hK]
    decide
  exact ⟨z, l, rfl, e.apply_symm_apply _, hsurj.bijective_of_nat_card_le hc,
    (fun i => by simpa only [z, Fin.cons_succ] using hy i),
    fun u => congrArg Multiplicative.toAdd (hzproj u), fun g hg => hLword ⟨g, hg⟩⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_orderEight_bottom_word_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_orderEight_bottom_word_basis

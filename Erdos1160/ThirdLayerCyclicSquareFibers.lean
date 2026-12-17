module

public import Erdos1160.ThirdLayerCentralStructure
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

local notation "R" => exponentTwoLayer (⊤ : Subgroup G)
local notation "K" => exponentTwoLayer R

private theorem cyclic_two_power_square_index {C : Type*} [CommGroup C] [Finite C] [IsCyclic C]
    {s : ℕ} (hs : Nat.card C = 2 ^ s) (hs₂ : 2 ≤ s) :
    (powMonoidHom 2 : C →* C).range.index = 2 := by
  rw [IsCyclic.index_powMonoidHom_range, hs, Nat.gcd_eq_right (dvd_pow_self 2 (by omega : s ≠ 0))]

private theorem cyclic_two_power_proper_le_squares {C : Type*} [CommGroup C] [Finite C] [IsCyclic C]
    {s : ℕ} (hs : Nat.card C = 2 ^ s) (hs₂ : 2 ≤ s) (H : Subgroup C) (hH : H ≠ ⊤) :
    H ≤ (powMonoidHom 2 : C →* C).range := by
  apply IsCyclic.subgroup_le_iff_index_dvd.mpr
  rw [cyclic_two_power_square_index hs hs₂]
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hs ▸ H.index_dvd_card)
  have hi₀ : i ≠ 0 := by
    intro hz
    apply hH
    exact Subgroup.index_eq_one.mp (by simpa [hz] using hi)
  rw [hi]
  exact dvd_pow_self 2 hi₀

private theorem cyclic_two_power_involution_mem_squares {C : Type*}
    [CommGroup C] [Finite C] [IsCyclic C] {s : ℕ} (hs : Nat.card C = 2 ^ s) (hs₂ : 2 ≤ s)
    (a : C) (ha : a ^ 2 = 1) :
    a ∈ (powMonoidHom 2 : C →* C).range := by
  let f : C →* C := powMonoidHom 2
  have hker : f.ker ≠ ⊤ := by
    intro h
    have hc : Nat.card C = 2 := by
      have hcard := IsCyclic.card_powMonoidHom_ker (G := C) 2
      rw [show (powMonoidHom 2 : C →* C).ker = ⊤ from h, card_top, hs,
        Nat.gcd_eq_right (dvd_pow_self 2 (by omega : s ≠ 0))] at hcard
      exact hs.trans hcard
    have hfour : 4 ≤ Nat.card C := by
      rw [hs]
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hs₂
    omega
  exact cyclic_two_power_proper_le_squares hs hs₂ f.ker hker ha

/-- Squaring in the second layer is a homomorphism when the third layer is central. -/
def centralThirdLayerSquareHom (hcent : K ≤ center G) : R →* K where
  toFun y := ⟨(y : G) ^ 2, square_mem_exponentTwoLayer y.property⟩
  map_one' := Subtype.ext (one_pow 2)
  map_mul' a b := Subtype.ext ((commute_of_central_nextLayer_of_le_exponentTwoLayer
    hcent le_rfl a b).mul_pow 2)

/-- The mixed commutator as a homomorphism into the central third layer. -/
def centralThirdLayerMixedHom (hcent : K ≤ center G) (x : G) : R →* K :=
  (centralCommutatorLeft hcent le_sup_left x).codRestrict K
    (fun y => mem_sup_left (commutator_mem_commutator y.property (mem_top x)))

/-- If the third layer is central cyclic and has order at least four,
it consists of squares of second-layer elements. -/
theorem centralThirdLayerSquareHom_surjective_of_cyclic [Finite G] [IsCyclic K] {s : ℕ}
    (hcent : K ≤ center G) (hs : Nat.card K = 2 ^ s) (hs₂ : 2 ≤ s) :
    Function.Surjective (centralThirdLayerSquareHom hcent) := by
  let : CommGroup K := IsCyclic.commGroup
  let f := centralThirdLayerSquareHom hcent
  let S := (powMonoidHom 2 : K →* K).range
  apply MonoidHom.range_eq_top.mp
  by_contra! hf
  have hfS : f.range ≤ S := cyclic_two_power_proper_le_squares hs hs₂ f.range hf
  let L := S.map (K).subtype
  have hLK : L ≤ K := map_subtype_le S
  let : L.Normal := normal_of_le_center (hLK.trans hcent)
  have hcomm : ⁅R, ⊤⁆ ≤ L := by
    apply commutator_le.mpr
    intro u hu x _
    let a : K := centralThirdLayerMixedHom hcent x ⟨u, hu⟩
    have ha : a ^ 2 = 1 := Subtype.ext (commutator_sq_eq_one_of_central_nextLayer hcent ⟨u, hu⟩ x)
    exact ⟨a, cyclic_two_power_involution_mem_squares hs hs₂ a ha, rfl⟩
  have hKL : K ≤ L := by
    apply sup_le hcomm
    apply normalClosure_le_normal
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨f ⟨y, hy⟩, hfS ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  have hS : S = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨b, hb, he⟩ := hKL a.property
    exact (Subtype.ext he : b = a) ▸ hb
  have hidx : S.index = 2 := cyclic_two_power_square_index hs hs₂
  rw [hS, Subgroup.index_top] at hidx
  exact (by decide : (1 : ℕ) ≠ 2) hidx

/-- The square times the mixed commutator, as a homomorphism to the third layer. -/
def centralThirdLayerTwistedSquareHom (hcent : K ≤ center G) (x : G) : R →* K := by
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun a b => Subtype.ext (mem_center_iff.mp (hcent b.property) a) }
  exact centralThirdLayerSquareHom hcent * centralThirdLayerMixedHom hcent x

@[simp]
theorem coe_centralThirdLayerTwistedSquareHom (hcent : K ≤ center G) (x : G) (u : R) :
    (centralThirdLayerTwistedSquareHom hcent x u : G) = (u : G) ^ 2 * ⁅(u : G), x⁆ :=
  rfl

/-- Multiplying a square by its mixed commutator preserves surjectivity onto
a central cyclic third layer of order at least four. -/
theorem centralThirdLayerTwistedSquareHom_surjective_of_cyclic [Finite G] [IsCyclic K] {s : ℕ}
    (hcent : K ≤ center G) (hs : Nat.card K = 2 ^ s) (hs₂ : 2 ≤ s) (x : G) :
    Function.Surjective (centralThirdLayerTwistedSquareHom hcent x) := by
  let : CommGroup K := IsCyclic.commGroup
  let f := centralThirdLayerSquareHom hcent
  let g := centralThirdLayerMixedHom hcent x
  let J := centralThirdLayerTwistedSquareHom hcent x
  let S := (powMonoidHom 2 : K →* K).range
  have hf : Function.Surjective f := centralThirdLayerSquareHom_surjective_of_cyclic hcent hs hs₂
  apply MonoidHom.range_eq_top.mp
  by_contra! hJ
  have hJS : J.range ≤ S := cyclic_two_power_proper_le_squares hs hs₂ J.range hJ
  have hS : S = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨u, rfl⟩ := hf a
    have hg : g u ∈ S := cyclic_two_power_involution_mem_squares hs hs₂ (g u) <|
      Subtype.ext (commutator_sq_eq_one_of_central_nextLayer hcent u x)
    have hj : J u ∈ S := hJS ⟨u, rfl⟩
    have he : f u = J u * (g u)⁻¹ := by
      change f u = (f u * g u) * (g u)⁻¹
      rw [mul_inv_cancel_right]
    rw [he]
    exact S.mul_mem hj (S.inv_mem hg)
  have hidx : S.index = 2 := cyclic_two_power_square_index hs hs₂
  rw [hS, Subgroup.index_top] at hidx
  exact (by decide : (1 : ℕ) ≠ 2) hidx

/-- Each twisted-square fiber has the size of the second quotient for a
central cyclic third layer of order at least four. -/
theorem natCard_twistedSquareFiber_of_cyclic_thirdLayer [Finite G] [IsCyclic K] {k s : ℕ}
    (hcent : K ≤ center G) (hs : Nat.card K = 2 ^ s) (hs₂ : 2 ≤ s)
    (hR : Nat.card R = 2 ^ (k + s)) (x : G) (z : K) :
    Nat.card {u : R // (u : G) ^ 2 * ⁅(u : G), x⁆ = (z : G)} = 2 ^ k := by
  let J := centralThirdLayerTwistedSquareHom hcent x
  have hJ : Function.Surjective J := centralThirdLayerTwistedSquareHom_surjective_of_cyclic hcent hs hs₂ x
  let e : {u : R // (u : G) ^ 2 * ⁅(u : G), x⁆ = (z : G)} ≃ J ⁻¹' {z} :=
    Equiv.subtypeEquivRight fun u => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hCard := Subgroup.card_ker_mul_card_of_surjective hJ
  rw [hs, hR, pow_add] at hCard
  exact (Nat.card_congr (e.trans (MonoidHom.fiberEquivKerOfSurjective hJ z))).trans
    (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) hCard)

/-- Targets outside the third layer have empty twisted-square fibers. -/
theorem natCard_twistedSquareFiber_le_of_cyclic_thirdLayer [Finite G] [IsCyclic K] {k s : ℕ}
    (hcent : K ≤ center G) (hs : Nat.card K = 2 ^ s) (hs₂ : 2 ≤ s)
    (hR : Nat.card R = 2 ^ (k + s)) (x : G) (z : R) :
    Nat.card {u : R // (u : G) ^ 2 * ⁅(u : G), x⁆ = (z : G)} ≤ 2 ^ k := by
  by_cases hz : (z : G) ∈ K
  · exact (natCard_twistedSquareFiber_of_cyclic_thirdLayer hcent hs hs₂ hR x ⟨z, hz⟩).le
  · have hempty : IsEmpty {u : R // (u : G) ^ 2 * ⁅(u : G), x⁆ = (z : G)} :=
      ⟨fun ⟨u, hu⟩ => hz (hu ▸ (centralThirdLayerTwistedSquareHom hcent x u).property)⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty)]
    exact Nat.zero_le _

/-- A cyclic third layer of even order has one nontrivial involution. -/
theorem exists_cyclicThirdLayer_involution [Finite G] [IsCyclic K] {s : ℕ}
    (hs : Nat.card K = 2 ^ s) (hs₀ : 0 < s) :
    ∃ z : K, z ≠ 1 ∧ z ^ 2 = 1 ∧ ∀ u : K, u ^ 2 = 1 → u = 1 ∨ u = z := by
  let : CommGroup K := IsCyclic.commGroup
  let L := (powMonoidHom 2 : K →* K).ker
  have hL : Nat.card L = 2 := by
    change Nat.card (powMonoidHom 2 : K →* K).ker = 2
    rw [IsCyclic.card_powMonoidHom_ker, hs, Nat.gcd_eq_right (dvd_pow_self 2 hs₀.ne')]
  obtain ⟨z, hzne, huniq⟩ := (Nat.card_eq_two_iff' (1 : L)).mp hL
  refine ⟨z, fun he => hzne (Subtype.ext he), z.property, fun u hu => ?_⟩
  by_cases hu₁ : u = 1
  · exact Or.inl hu₁
  · let u₀ : L := ⟨u, hu⟩
    exact Or.inr (congrArg Subtype.val (huniq u₀ (fun he => hu₁ (congrArg Subtype.val he))))

end Erdos1160

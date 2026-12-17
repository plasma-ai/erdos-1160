module

public import Erdos1160.ThirdLayerBasisCoordinates

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160

open Higman

private theorem bitWord_mem_of_images_mem {G H : Type*} [Group G] [Group H] (f : H →* G)
    (L : Subgroup G) {d : ℕ} (a : Fin d → H) (ha : ∀ i, f (a i) ∈ L) (v : Fin d → ZMod 2) :
    f (bitWord a v) ∈ L := by
  induction d with
  | zero => rw [bitWord, map_one]; exact L.one_mem
  | succ d ih =>
    rw [bitWord, map_mul, map_pow]
    exact L.mul_mem (ih _ (fun j => ha j.succ) _) (L.pow_mem (ha 0) _)

/-- A group homomorphism preserves an ordered binary word. -/
theorem map_bitWord_hom {G H : Type*} [Group G] [Group H] (f : G →* H)
    {d : ℕ} (a : Fin d → G) (v : Fin d → ZMod 2) :
    f (bitWord a v) = bitWord (f ∘ a) v := by
  induction d with
  | zero => exact map_one f
  | succ d ih => rw [bitWord, bitWord, map_mul, map_pow, ih]; rfl

/-- Lifts of the first two binary bases and a binary word parametrization of the
third layer give coordinates in the second layer and in the full group. -/
theorem thirdLayer_words_of_lifts {G : Type*} [Group G] {d k t : ℕ}
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (z : Fin t → exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)))
    (hz : Function.Bijective (bitWord z))
    (x : Fin d → G) (y : Fin k → exponentTwoLayer (⊤ : Subgroup G)) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let hKR : K ≤ R := exponentTwoLayer_le R
    (∀ i, v (Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x i, mem_top _⟩)) =
      Pi.single i 1) →
    (∀ j, w (Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) (y j))) = Pi.single j 1) →
      Function.Bijective (fun p : (Fin k → ZMod 2) × (Fin t → ZMod 2) =>
        bitWord y p.1 * bitWord (Subgroup.inclusion hKR ∘ z) p.2) ∧
      Function.Bijective (fun p : (Fin d → ZMod 2) × (Fin k → ZMod 2) × (Fin t → ZMod 2) =>
        ((bitWord y p.2.1 * bitWord (Subgroup.inclusion hKR ∘ z) p.2.2 : R) : G) * bitWord x p.1) ∧
      (∀ p : (Fin k → ZMod 2) × (Fin t → ZMod 2),
        w (Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R)
          (bitWord y p.1 * bitWord (Subgroup.inclusion hKR ∘ z) p.2))) = p.1) ∧
      closure (Set.range (thirdLayerBasisGenerators (fun l => (z l : G)) (fun j => (y j : G)) x)) = ⊤ := by
  dsimp only
  intro hxv hyw
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hKR : K ≤ R := exponentTwoLayer_le R
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let qW := QuotientGroup.mk' (K.subgroupOf R)
  let πV : G →* Multiplicative (Fin d → ZMod 2) :=
    v.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp
      (qV.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom)
  let πW : R →* Multiplicative (Fin k → ZMod 2) := w.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp qW
  have hπV (g : G) : πV g = Multiplicative.ofAdd (v (Additive.ofMul (qV ⟨g, mem_top g⟩))) := rfl
  have hπW (r : R) : πW r = Multiplicative.ofAdd (w (Additive.ofMul (qW r))) := rfl
  have hVker (g : G) : πV g = 1 ↔ g ∈ R := by
    rw [hπV]
    change v (Additive.ofMul (qV ⟨g, mem_top g⟩)) = 0 ↔ g ∈ R
    rw [← map_zero v, v.injective.eq_iff]
    change (⟨g, mem_top g⟩ : (⊤ : Subgroup G)) ∈ qV.ker ↔ g ∈ R
    rw [show qV.ker = R.subgroupOf ⊤ from QuotientGroup.ker_mk' _]
    rfl
  have hWker (r : R) : πW r = 1 ↔ (r : G) ∈ K := by
    rw [hπW]
    change w (Additive.ofMul (qW r)) = 0 ↔ (r : G) ∈ K
    rw [← map_zero w, w.injective.eq_iff]
    change r ∈ qW.ker ↔ (r : G) ∈ K
    rw [show qW.ker = K.subgroupOf R from QuotientGroup.ker_mk' _]
    rfl
  let I : K →* R := Subgroup.inclusion hKR
  have hx (i : Fin d) : πV (x i) = Multiplicative.ofAdd (Pi.single i 1) := by rw [hπV, hxv]
  have hy' (j : Fin k) : πW (y j) = Multiplicative.ofAdd (Pi.single j 1) := by rw [hπW, hyw]
  have hxword := map_bitWord_coordinates πV x hx
  have hyword := map_bitWord_coordinates πW y hy'
  let u (a : Fin t → ZMod 2) : R := bitWord (I ∘ z) a
  have huword (a : Fin t → ZMod 2) : u a = I (bitWord z a) :=
    (map_bitWord_hom I z a).symm
  have hπu (a : Fin t → ZMod 2) : πW (u a) = 1 := by
    rw [hWker, huword]
    exact (bitWord z a).property
  have hui : Function.Injective u := by
    intro a b h
    rw [huword, huword] at h
    exact hz.1 (Subgroup.inclusion_injective hKR h)
  let c (p : (Fin k → ZMod 2) × (Fin t → ZMod 2)) : R := bitWord y p.1 * u p.2
  have hc : Function.Bijective c := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      change bitWord y a * u b = bitWord y a' * u b' at h
      have hh := congrArg πW h
      rw [map_mul, map_mul, hyword, hyword, hπu, hπu, mul_one, mul_one] at hh
      have ha := Multiplicative.ofAdd.injective hh
      subst a'
      exact Prod.ext rfl (hui (mul_left_cancel h))
    · intro r
      let a := (πW r).toAdd
      let r₀ := (bitWord y a)⁻¹ * r
      have hr₀ : (r₀ : G) ∈ K := hWker r₀ |>.mp (by
        change πW ((bitWord y a)⁻¹ * r) = 1
        rw [map_mul, map_inv, hyword, show Multiplicative.ofAdd a = πW r from rfl, inv_mul_cancel])
      let rK : K := ⟨r₀, hr₀⟩
      obtain ⟨b, hb⟩ := hz.2 rK
      refine ⟨(a, b), ?_⟩
      change bitWord y a * u b = r
      rw [huword, hb]
      change bitWord y a * ((bitWord y a)⁻¹ * r) = r
      exact mul_inv_cancel_left _ _
  let C (p : (Fin d → ZMod 2) × (Fin k → ZMod 2) × (Fin t → ZMod 2)) : G := (c p.2 : G) * bitWord x p.1
  have hC : Function.Bijective C := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      change (c b : G) * bitWord x a = (c b' : G) * bitWord x a' at h
      have hh := congrArg πV h
      rw [map_mul, map_mul, hxword, hxword, (hVker _).mpr (c b).property,
        (hVker _).mpr (c b').property, one_mul, one_mul] at hh
      have ha := Multiplicative.ofAdd.injective hh
      subst a'
      exact Prod.ext rfl (hc.1 (Subtype.ext (mul_right_cancel h)))
    · intro g
      let a := (πV g).toAdd
      let u := g * (bitWord x a)⁻¹
      have hu : u ∈ R := hVker u |>.mp (by
        change πV (g * (bitWord x a)⁻¹) = 1
        rw [map_mul, map_inv, hxword, show Multiplicative.ofAdd a = πV g from rfl, mul_inv_cancel])
      obtain ⟨b, hb⟩ := hc.2 ⟨u, hu⟩
      refine ⟨(a, b), ?_⟩
      change (c b : G) * bitWord x a = g
      rw [hb]
      change (g * (bitWord x a)⁻¹) * bitWord x a = g
      exact inv_mul_cancel_right _ _
  have hproj (p : (Fin k → ZMod 2) × (Fin t → ZMod 2)) :
      w (Additive.ofMul (qW (c p))) = p.1 := by
    apply Multiplicative.ofAdd.injective
    change πW (bitWord y p.1 * u p.2) = _
    rw [map_mul, hyword, hπu, mul_one]
  refine ⟨hc, hC, hproj, ?_⟩
  let L := closure (Set.range (thirdLayerBasisGenerators (fun l => (z l : G)) (fun j => (y j : G)) x))
  have hLx (i : Fin d) : x i ∈ L :=
    subset_closure ⟨i.natAdd (t + k), by simp [thirdLayerBasisGenerators]⟩
  have hLy (j : Fin k) : (y j : G) ∈ L :=
    subset_closure ⟨(j.natAdd t).castAdd d, by simp [thirdLayerBasisGenerators]⟩
  have hLz (l : Fin t) : (z l : G) ∈ L :=
    subset_closure ⟨(l.castAdd k).castAdd d, by simp [thirdLayerBasisGenerators]⟩
  apply top_unique
  intro g _
  obtain ⟨p, rfl⟩ := hC.2 g
  have hLyword := bitWord_mem_of_images_mem R.subtype L y hLy p.2.1
  have hLzword := bitWord_mem_of_images_mem R.subtype L (I ∘ z) hLz p.2.2
  have hLxword := bitWord_mem_of_images_mem (MonoidHom.id G) L x hLx p.1
  exact L.mul_mem (L.mul_mem hLyword hLzword) hLxword

end Erdos1160

/-- info: 'Erdos1160.thirdLayer_words_of_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.thirdLayer_words_of_lifts

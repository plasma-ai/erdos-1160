module

public import Mathlib.Data.ZMod.Basic
import Erdos1160.ClassThreeRawMove
import Erdos1160.OrderEightyOneAbelianLifts
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cube coordinates in central extensions of exponent-three groups
-/

@[expose] public section

namespace Erdos1160

private theorem cube_mul_of_central_order_three {G H : Type*} [Group G] [CommGroup H]
    (π : G →* H) {z : G} (hz : orderOf z = 3)
    (hker : π.ker = Subgroup.zpowers z) (hcentral : ∀ t : G, Commute z t) (x y : G) :
    (x * y) ^ 3 = x ^ 3 * y ^ 3 := by
  obtain ⟨a, ha⟩ := order81_commutation_chart_parameter hker hz x y
  have hyx : y * x = x * y * z ^ (a : ℕ) := by
    rw [ha, mul_assoc, ((hcentral (x * y)).pow_left (a : ℕ)).eq]
  have hy2x : y ^ 2 * x = x * y ^ 2 * z ^ ((a : ℕ) * 2) := by
    simpa only [pow_one, Nat.mul_one] using centralSwapPowers hcentral hyx 1 2
  have hzz : z ^ 3 = 1 := by simpa only [hz] using pow_orderOf_eq_one z
  calc
    (x * y) ^ 3 = x * (y * x) * y * x * y := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = x ^ 2 * y ^ 2 * z ^ (a : ℕ) * x * y := by
      rw [hyx, ← mul_assoc x (x * y),
        ((hcentral y).pow_left (a : ℕ)).right_comm (x * (x * y))]
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = x ^ 2 * (y ^ 2 * x) * y * z ^ (a : ℕ) := by
      rw [((hcentral x).pow_left (a : ℕ)).right_comm (x ^ 2 * y ^ 2),
        ((hcentral y).pow_left (a : ℕ)).right_comm (x ^ 2 * y ^ 2 * x)]
      simp only [mul_assoc]
    _ = x ^ 3 * y ^ 3 * z ^ ((a : ℕ) * 2) * z ^ (a : ℕ) := by
      rw [hy2x, ← mul_assoc (x ^ 2) (x * y ^ 2),
        ((hcentral y).pow_left ((a : ℕ) * 2)).right_comm (x ^ 2 * (x * y ^ 2))]
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = x ^ 3 * y ^ 3 := by
      rw [mul_assoc, ← pow_add, show (a : ℕ) * 2 + a = 3 * a by omega, pow_mul, hzz]
      simp


private abbrev C3 := Multiplicative (ZMod 3)

private def gen : C3 := Multiplicative.ofAdd (1 : ZMod 3)

private theorem c3_cube (x : C3) : x ^ 3 = 1 := by
  apply Multiplicative.toAdd.injective
  change (3 : ℕ) • x.toAdd = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem exists_cube_character {G H : Type*} [Group G] [CommGroup H] (π : G →* H)
    (hπ : Function.Surjective π) (hH : ∀ q : H, q ^ 3 = 1) {z : G}
    (hz : orderOf z = 3) (hker : π.ker = Subgroup.zpowers z)
    (hcentral : ∀ t : G, Commute z t) :
    ∃ f : H →* C3, ∀ x : G, (f (π x) = 1 → x ^ 3 = 1) ∧
      (f (π x) = gen → x ^ 3 = z) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let z₀ : Subgroup.zpowers z := ⟨z, Subgroup.mem_zpowers z⟩
  let e : Subgroup.zpowers z ≃* C3 :=
    mulEquivOfPrimeCardEq ((Nat.card_zpowers z).trans hz)
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3))
  let s : ZMod 3 := (e z₀).toAdd
  have hs : s ≠ 0 := by
    intro h
    have he : e z₀ = 1 := Multiplicative.toAdd.injective h
    have hz₀ : z₀ = 1 := e.map_eq_one_iff.mp he
    have hz' : z = 1 := congrArg Subtype.val hz₀
    simp [hz'] at hz
  let scale : C3 →* C3 :=
    { toFun := fun t => Multiplicative.ofAdd (s⁻¹ * t.toAdd)
      map_one' := by change Multiplicative.ofAdd (s⁻¹ * 0) = 1; rw [mul_zero]; rfl
      map_mul' := fun a b => by
        apply Multiplicative.toAdd.injective
        change s⁻¹ * (a.toAdd + b.toAdd) = s⁻¹ * a.toAdd + s⁻¹ * b.toAdd
        exact mul_add _ _ _ }
  have hinj : Function.Injective scale := by
    intro a b hab
    apply Multiplicative.toAdd.injective
    have he : s⁻¹ * a.toAdd = s⁻¹ * b.toAdd := congrArg Multiplicative.toAdd hab
    exact mul_left_cancel₀ (inv_ne_zero hs) he
  have hscale : scale (e z₀) = gen := by
    apply Multiplicative.toAdd.injective
    exact inv_mul_cancel₀ hs
  let c : G →* Subgroup.zpowers z :=
    { toFun := fun x => ⟨x ^ 3, order81_pow_mem_chart_kernel hker (hH (π x))⟩
      map_one' := by ext; simp
      map_mul' := fun x y => Subtype.ext (cube_mul_of_central_order_three π hz hker hcentral x y) }
  let d : G →* C3 := scale.comp (e.toMonoidHom.comp c)
  have hd : π.ker ≤ d.ker := by
    intro x hx
    rw [hker] at hx
    obtain ⟨a, ha⟩ := order81_exists_zpowers_three_word hz hx
    suffices c x = 1 by simp [d, this]
    apply Subtype.ext
    change x ^ 3 = 1
    rw [← ha, ← pow_mul, Nat.mul_comm, pow_mul,
      show z ^ 3 = 1 by simpa only [hz] using pow_orderOf_eq_one z, one_pow]
  let f := π.liftOfSurjective hπ ⟨d, hd⟩
  have hf (x : G) : f (π x) = scale (e (c x)) :=
    π.liftOfRightInverse_comp_apply (Function.surjInv hπ)
      (Function.rightInverse_surjInv hπ) ⟨d, hd⟩ x
  refine ⟨f, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    have he : scale (e (c x)) = scale (e 1) := by rw [← hf x, hx, map_one, map_one]
    exact congrArg Subtype.val (e.injective (hinj he))
  · intro hx
    have he : scale (e (c x)) = scale (e z₀) := (hf x).symm.trans (hx.trans hscale.symm)
    exact congrArg Subtype.val (e.injective (hinj he))

private abbrev FourCoordinates := Fin 4 → C3

private def coordinateGen (i : Fin 4) : FourCoordinates := Pi.mulSingle i gen

private theorem coordinate_gen_pow (i : Fin 4) (x : C3) :
    coordinateGen i ^ x.toAdd.val = Pi.mulSingle i x := by
  have hx : gen ^ x.toAdd.val = x := by
    apply Multiplicative.toAdd.injective
    change x.toAdd.val • (1 : ZMod 3) = x.toAdd
    rw [nsmul_one, ZMod.natCast_zmod_val]
  funext j
  change ((Pi.mulSingle i gen : FourCoordinates) j) ^ x.toAdd.val =
    (Pi.mulSingle i x : FourCoordinates) j
  rcases eq_or_ne j i with rfl | h
  · simpa only [Pi.mulSingle_eq_same] using hx
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, one_pow]

private theorem exists_first_coordinate_of_nontrivial
    (f : FourCoordinates →* C3) (j : Fin 4) (hj : f (coordinateGen j) ≠ 1) :
    ∃ e : FourCoordinates ≃* FourCoordinates, ∀ v, e v 0 = f v := by
  let s := Equiv.swap (0 : Fin 4) j
  let E : FourCoordinates →* FourCoordinates :=
    { toFun := fun v i => if i = 0 then f v else v (s i)
      map_one' := by funext i; by_cases hi : i = 0 <;> simp [hi]
      map_mul' := by intro x y; funext i; by_cases hi : i = 0 <;> simp [hi] }
  have hE : Function.Injective E := (injective_iff_map_eq_one E).2 (by
    intro v hv
    have h0 : f v = 1 := by simpa [E] using congrFun hv 0
    have ho (i : Fin 4) (hi : i ≠ j) : v i = 1 := by
      have hsi : s.symm i ≠ 0 := by
        intro h
        have := congrArg s h
        simp [s] at this
        exact hi this
      simpa [E, hsi] using congrFun hv (s.symm i)
    have hvj : v = Pi.mulSingle j (v j) := by
      funext i
      rcases eq_or_ne i j with rfl | hi
      · rw [Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne hi, ho i hi]
    have horder : orderOf (f (coordinateGen j)) = 3 :=
      orderOf_eq_prime (c3_cube _) hj
    have hdiv : 3 ∣ (v j).toAdd.val := by
      have hp : (f (coordinateGen j)) ^ (v j).toAdd.val = 1 := by
        rw [← map_pow, coordinate_gen_pow, ← hvj, h0]
      have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hp
      simpa only [horder] using hdiv
    have hz : (v j).toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _)
    calc
      v = coordinateGen j ^ (v j).toAdd.val := hvj.trans (coordinate_gen_pow j (v j)).symm
      _ = 1 := by rw [hz, pow_zero])
  refine ⟨MulEquiv.ofBijective E ⟨hE, Finite.surjective_of_injective hE⟩, ?_⟩
  intro v
  change (if (0 : Fin 4) = 0 then f v else v (s 0)) = f v
  exact ite_eq_left rfl

/-- Choose coordinate lifts whose cubes are trivial, except for a possible cube equal to the
central generator in the first coordinate. -/
theorem exists_normalized_cube_lifts_four {G : Type*} [Group G]
    (π : G →* (Fin 4 → Multiplicative (ZMod 3))) (hπ : Function.Surjective π)
    (z : G) (hz : orderOf z = 3) (hker : π.ker = Subgroup.zpowers z)
    (hcentral : ∀ t : G, Commute z t) :
    ∃ (e : (Fin 4 → Multiplicative (ZMod 3)) ≃* (Fin 4 → Multiplicative (ZMod 3)))
      (x : Fin 4 → G) (a : Fin 2),
      (∀ i, e (π (x i)) = Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 3))) ∧
      (∀ i, x i ^ 3 = z ^ (if i = 0 then (a : ℕ) else 0)) := by
  have hQ (q : FourCoordinates) : q ^ 3 = 1 := funext fun i => c3_cube (q i)
  obtain ⟨f, hf⟩ := exists_cube_character π hπ hQ hz hker hcentral
  by_cases h : ∀ i, f (coordinateGen i) = 1
  · choose x hx using fun i : Fin 4 => hπ (coordinateGen i)
    refine ⟨MulEquiv.refl _, x, 0, hx, ?_⟩
    intro i
    have hc := (hf (x i)).1 ((congrArg f (hx i)).trans (h i))
    simpa using hc
  · obtain ⟨j, hj⟩ := not_forall.mp h
    obtain ⟨e, he⟩ := exists_first_coordinate_of_nontrivial f j hj
    choose x hx using fun i : Fin 4 => (e.surjective.comp hπ) (coordinateGen i)
    refine ⟨e, x, 1, hx, ?_⟩
    intro i
    have hi : f (π (x i)) = coordinateGen i 0 := (he _).symm.trans (congrFun (hx i) 0)
    rcases eq_or_ne i 0 with rfl | hi0
    · have hc := (hf (x 0)).2 (hi.trans (Pi.mulSingle_eq_same _ _))
      simpa using hc
    · have hc := (hf (x i)).1 (hi.trans (Pi.mulSingle_eq_of_ne (Ne.symm hi0) _))
      simpa [hi0] using hc

end Erdos1160

/-- info: 'Erdos1160.exists_normalized_cube_lifts_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.exists_normalized_cube_lifts_four

module

public import Erdos1160.PrimeSquareAndFifteen
import Mathlib.GroupTheory.PGroup

/-!
# Coordinates for nonabelian groups of order twenty-seven

The center has order three and the quotient by the center is a product of two cyclic groups
of order three. Lift the two quotient generators and use their commutator as the central generator.
-/

@[expose] public section

namespace Erdos1160

private theorem center_card_of_noncommutative {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 27) (hnc : ¬ IsMulCommutative G) :
    Nat.card (Subgroup.center G) = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hkpos, hk⟩ := IsPGroup.card_center_eq_prime_pow
    (p := 3) (n := 3) hG (by decide)
  have hkone : k = 1 := by
    by_contra hne
    have hktwo : 2 ≤ k := by omega
    have hcyclic : IsCyclic (G ⧸ Subgroup.center G) := by
      apply isCyclic_of_card_dvd_prime (p := 3)
      rw [← mul_dvd_mul_iff_left (show (9 : ℕ) ≠ 0 by decide),
        show (9 : ℕ) * 3 = 27 by decide, ← hG, ← (Subgroup.center G).card_mul_index]
      apply mul_dvd_mul_right
      rw [hk]
      exact Nat.pow_dvd_pow 3 hktwo
    exact hnc (isMulCommutative_of_isCyclic_quotient_center_self G)
  simpa [hkone] using hk

private theorem noncyclic_order_nine {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 9) (hnot : ¬ IsCyclic G) :
    Nonempty (G ≃* Multiplicative (ZMod 3 × ZMod 3)) := by
  classical
  let : Finite (Multiplicative (ZMod 9)) := inferInstanceAs (Finite (ZMod 9))
  let : Finite (Multiplicative (ZMod 3 × ZMod 3)) := inferInstanceAs (Finite (ZMod 3 × ZMod 3))
  let A := FiniteGrp.of (Multiplicative (ZMod 9))
  let B := FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3))
  have hA : Nat.card A = 9 := by
    change Nat.card (Multiplicative (ZMod 9)) = 9
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB : Nat.card B = 9 := by
    change Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  let : IsCyclic A := inferInstanceAs (IsCyclic (Multiplicative (ZMod 9)))
  have hne : cls A ≠ cls B := by
    intro h
    obtain ⟨e⟩ := (cls_eq_iff A B).mp h
    have hexp : Monoid.exponent B = 3 := by
      change AddMonoid.exponent (ZMod 3 × ZMod 3) = 3
      simp [AddMonoid.exponent_prod]
    exact ((not_isCyclic_iff_exponent_eq_prime Nat.prime_three hB).mpr hexp)
      (e.isCyclic.mp inferInstance)
  have hsub : {cls A, cls B} ⊆ cls '' {H : FiniteGrp.{0} | Nat.card H = 9} := by
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    obtain rfl | rfl := hc
    · exact ⟨A, hA, rfl⟩
    · exact ⟨B, hB, rfl⟩
  have heq : {cls A, cls B} = cls '' {H : FiniteGrp.{0} | Nat.card H = 9} := by
    apply Set.eq_of_subset_of_ncard_le hsub (ht := classes_finite 9)
    rw [Set.ncard_pair hne]
    exact g_nine.le
  have hmem : cls (FiniteGrp.of G) ∈ ({cls A, cls B} : Set _) := by
    rw [heq]
    exact ⟨FiniteGrp.of G, hG, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  obtain ha | hb := hmem
  · obtain ⟨e⟩ := (cls_eq_iff (FiniteGrp.of G) A).mp ha
    exact (hnot (e.isCyclic.mpr inferInstance)).elim
  · exact (cls_eq_iff (FiniteGrp.of G) B).mp hb

/-- Each nonabelian group of order twenty-seven has central commutator coordinates. -/
theorem orderTwentySeven_chart_exists {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 27) (hnc : ¬ IsMulCommutative G) :
    ∃ (a b : Fin 3) (x y z : G), (∀ t : G, Commute z t) ∧ z ^ 3 = 1 ∧
      x ^ 3 = z ^ (a : ℕ) ∧ y ^ 3 = z ^ (b : ℕ) ∧ y * x = z * x * y ∧
      Function.Bijective (fun t : Fin 3 × Fin 3 × Fin 3 =>
        x ^ (t.1 : ℕ) * y ^ (t.2.1 : ℕ) * z ^ (t.2.2 : ℕ)) := by
  classical
  let Z := Subgroup.center G
  have hZ : Nat.card Z = 3 := center_card_of_noncommutative hG hnc
  have hQ : Nat.card (G ⧸ Z) = 9 := by
    have h := Z.card_mul_index
    rw [hZ, hG] at h
    rw [← Z.index_eq_card]
    omega
  have hQnon : ¬ IsCyclic (G ⧸ Z) := by
    intro hc
    exact hnc (isMulCommutative_of_isCyclic_quotient_center_self G)
  obtain ⟨e⟩ := noncyclic_order_nine hQ hQnon
  let f := e.toMonoidHom.comp (QuotientGroup.mk' Z)
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective Z)
  have hker : f.ker = Z := by
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  obtain ⟨x, hx⟩ := hf (Multiplicative.ofAdd (1, 0))
  obtain ⟨y, hy⟩ := hf (Multiplicative.ofAdd (0, 1))
  have hdecomp (g : G) :
      ∃ (i j : Fin 3) (u : Z), x ^ (i : ℕ) * y ^ (j : ℕ) * (u : G) = g := by
    let v : ZMod 3 × ZMod 3 := Multiplicative.toAdd (f g)
    let i : Fin 3 := ⟨v.1.val, ZMod.val_lt _⟩
    let j : Fin 3 := ⟨v.2.val, ZMod.val_lt _⟩
    have heq : f (x ^ (i : ℕ) * y ^ (j : ℕ)) = f g := by
      rw [map_mul, map_pow, map_pow, hx, hy]
      change (i : ℕ) • (1, 0) + (j : ℕ) • (0, 1) = v
      apply Prod.ext <;> simp [i, j, nsmul_eq_mul]
    let u := (x ^ (i : ℕ) * y ^ (j : ℕ))⁻¹ * g
    have hu : u ∈ Z := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    exact ⟨i, j, ⟨u, hu⟩, by simp [u, mul_assoc]⟩
  let z := y * x * (x * y)⁻¹
  have hyx : y * x = z * x * y := by
    simp [z, mul_assoc]
  have hz : z ∈ Z := by
    rw [← hker, MonoidHom.mem_ker]
    change f (y * x * (x * y)⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_mul, mul_comm (f y) (f x), mul_inv_cancel]
  have hcentral (t : G) : Commute z t := (Subgroup.mem_center_iff.mp hz t).symm
  have hzne : z ≠ 1 := by
    intro he
    have hyxCommute : Commute y x := by
      change y * x = x * y
      simpa [he] using hyx
    have hxy := hyxCommute.symm
    apply hnc
    refine ⟨⟨fun g h => ?_⟩⟩
    obtain ⟨i, j, u, rfl⟩ := hdecomp g
    obtain ⟨i', j', v, rfl⟩ := hdecomp h
    have hu (t : G) : Commute (u : G) t := (Subgroup.mem_center_iff.mp u.property t).symm
    have hv (t : G) : Commute (v : G) t := (Subgroup.mem_center_iff.mp v.property t).symm
    have hxw : Commute (x ^ (i : ℕ)) (x ^ (i' : ℕ) * y ^ (j' : ℕ) * (v : G)) :=
      (((Commute.refl x).pow_pow _ _).mul_right (hxy.pow_pow _ _)).mul_right (hv _).symm
    have hyw : Commute (y ^ (j : ℕ)) (x ^ (i' : ℕ) * y ^ (j' : ℕ) * (v : G)) :=
      ((hxy.symm.pow_pow _ _).mul_right ((Commute.refl y).pow_pow _ _)).mul_right (hv _).symm
    exact ((hxw.mul_left hyw).mul_left (hu _)).eq
  have hzpow : z ^ 3 = 1 := by
    have h := pow_card_eq_one' (x := (⟨z, hz⟩ : Z))
    rw [hZ] at h
    exact congrArg Subtype.val h
  have hzorder : orderOf z = 3 := orderOf_eq_prime hzpow hzne
  have hzpowers : Subgroup.zpowers z = Z :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz) (by rw [Nat.card_zpowers, hzorder, hZ])
  have hrepr {u : G} (hu : u ∈ Z) : ∃ k : Fin 3, z ^ (k : ℕ) = u := by
    have hzfin : IsOfFinOrder z := isOfFinOrder_of_finite z
    have hmem := hzfin.mem_zpowers_iff_mem_range_orderOf.mp (hzpowers ▸ hu)
    obtain ⟨k, hk, hku⟩ := Finset.mem_image.mp hmem
    exact ⟨⟨k, by simpa [hzorder] using hk⟩, hku⟩
  have hxcube : x ^ 3 ∈ Z := by
    rw [← hker, MonoidHom.mem_ker, map_pow, hx]
    decide
  have hycube : y ^ 3 ∈ Z := by
    rw [← hker, MonoidHom.mem_ker, map_pow, hy]
    decide
  obtain ⟨a, ha⟩ := hrepr hxcube
  obtain ⟨b, hb⟩ := hrepr hycube
  refine ⟨a, b, x, y, z, hcentral, hzpow, ha.symm, hb.symm, hyx, ?_⟩
  let := Fintype.ofFinite G
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro g
    obtain ⟨i, j, u, hu⟩ := hdecomp g
    obtain ⟨k, hk⟩ := hrepr u.property
    exact ⟨(i, j, k), by simpa only [hk] using hu⟩
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG, Nat.card_prod, Nat.card_prod,
      Nat.card_fin]

end Erdos1160

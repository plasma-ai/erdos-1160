module

public import Erdos1160.Classes
public import Erdos1160.OrderEightyOneChart
import Erdos1160.OrderEightyOneKernel
import Erdos1160.OrderTwentySevenChart
import Erdos1160.OrderTwentySevenStructure
import Erdos1160.ClassThreeRawMove

/-!
# Central extensions with nonabelian quotient of order twenty-seven

Choose two lifts of the normalized quotient generators and use their commutator
as the third generator. The central kernel supplies a fourth generator.
Two cube corrections and two commutator corrections determine the chart.
-/

@[expose] public section

namespace Erdos1160

private theorem orderEightyOne_nonabelian_chart_exists {G : Type} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hG : Nat.card G = 81) (hK : Nat.card K = 3)
    (hcentral : K ≤ Subgroup.center G) (hnc : ¬ ∀ a b : G ⧸ K, a * b = b * a) :
    ∃ (a : Fin 2) (b c p q : Fin 3) (x y z w : G),
      orderEightyOneChartRel a b c p q x y z w ∧
      Function.Bijective (orderEightyOneWord x y z w) := by
  classical
  let π := QuotientGroup.mk' K
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hker : π.ker = K := QuotientGroup.ker_mk' K
  have hQcard := order_eighty_one_quotient_card hG K hK
  obtain ⟨a, b, x₀, y₀, z₀, hz₀, hz₀cube, hx₀, hy₀, hyx₀, hword₀⟩ :=
    orderTwentySeven_chart_exists hQcard (fun h => hnc h.is_comm.comm)
  obtain ⟨a, x₀, y₀, z₀, hz₀, hz₀cube, hx₀, hy₀, hyx₀, hword₀⟩ :=
    orderTwentySeven_normalized_chart a b x₀ y₀ z₀ hz₀ hz₀cube hx₀ hy₀ hyx₀ hword₀
  obtain ⟨x, hx⟩ := hπ x₀
  obtain ⟨y, hy⟩ := hπ y₀
  let z := (x * y)⁻¹ * (y * x)
  have hyx : y * x = x * y * z := by
    rw [show z = (x * y)⁻¹ * (y * x) from rfl, mul_inv_cancel_left]
  have hz : π z = z₀ := by
    change π ((x * y)⁻¹ * (y * x)) = z₀
    rw [map_mul, map_inv, map_mul, map_mul, hx, hy, hyx₀, mul_assoc z₀ x₀ y₀,
      (hz₀ (x₀ * y₀)).eq, inv_mul_cancel_left]
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨w', hw'⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 (by rw [hK])
  let w : G := w'
  have hwOrder : orderOf w = 3 := (Subgroup.orderOf_coe w').trans hw'
  have hw3 : w ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hwOrder ▸ dvd_rfl)
  have hw (t : G) : Commute w t :=
    (Subgroup.mem_center_iff.mp (hcentral w'.property) t).symm
  have hpow : Subgroup.zpowers w = K :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr w'.property)
      (by rw [Nat.card_zpowers, hwOrder, hK])
  have hrepr {g : G} (hg : π g = 1) : ∃ i : Fin 3, w ^ (i : ℕ) = g := by
    have hmem : g ∈ Subgroup.zpowers w := by
      rw [hpow, ← hker, MonoidHom.mem_ker]
      exact hg
    obtain ⟨i, hi, hig⟩ := Finset.mem_image.mp
      ((isOfFinOrder_of_finite w).mem_zpowers_iff_mem_range_orderOf.mp hmem)
    exact ⟨⟨i, by simpa [hwOrder] using hi⟩, hig⟩
  have hxcubeKernel : π ((z ^ (a : ℕ))⁻¹ * x ^ 3) = 1 := by
    rw [map_mul, map_inv, map_pow, map_pow, hz, hx, hx₀, inv_mul_cancel]
  have hycubeKernel : π (y ^ 3) = 1 := by rw [map_pow, hy, hy₀]
  obtain ⟨b, hb⟩ := hrepr hxcubeKernel
  obtain ⟨c, hc⟩ := hrepr hycubeKernel
  have hxcube : x ^ 3 = z ^ (a : ℕ) * w ^ (b : ℕ) := by
    rw [hb, mul_inv_cancel_left]
  have hcommutation (t : G) :
      ∃ i : Fin 3, z * t = t * z * w ^ (i : ℕ) := by
    have hmem : π ((t * z)⁻¹ * (z * t)) = 1 := by
      rw [map_mul π ((t * z)⁻¹) (z * t), map_inv π (t * z), map_mul π t z,
        map_mul π z t, hz, (hz₀ (π t)).eq, inv_mul_cancel]
    obtain ⟨i, hi⟩ := hrepr hmem
    exact ⟨i, by rw [hi, mul_inv_cancel_left]⟩
  obtain ⟨p, hzx⟩ := hcommutation x
  obtain ⟨q, hzy⟩ := hcommutation y
  have hzcube : z ^ 3 = 1 :=
    classThreeCommutatorCube hw hyx hzx hzy hw3 (hc ▸ (hw x).pow_left (c : ℕ))
  refine ⟨a, b, c, p, q, x, y, z, w, ⟨hw, hxcube, hc.symm, hzcube, hw3, hyx, hzx, hzy⟩, ?_⟩
  let := Fintype.ofFinite G
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro g
    obtain ⟨⟨i, j, k⟩, hg⟩ := hword₀.surjective (π g)
    let u := x ^ (i : ℕ) * y ^ (j : ℕ) * z ^ (k : ℕ)
    have hu : π u = π g := by
      change π (x ^ (i : ℕ) * y ^ (j : ℕ) * z ^ (k : ℕ)) = π g
      simpa only [map_mul, map_pow, hx, hy, hz, orderTwentySevenWord] using hg
    have hmem : π (u⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hu, inv_mul_cancel]
    obtain ⟨l, hl⟩ := hrepr hmem
    exact ⟨(i, j, k, l), by change u * w ^ (l : ℕ) = g; rw [hl, mul_inv_cancel_left]⟩
  · simp [← Nat.card_eq_fintype_card, hG, Nat.card_prod, Nat.card_fin]

/-- At most 162 models cover the order-81 groups whose quotient by a specified
central subgroup of order three is nonabelian. -/
theorem exists_orderEightyOneNonabelianQuotientModels :
    ∃ f : (Fin 2 × Fin 3 × Fin 3 × Fin 3 × Fin 3) → FiniteGrp.{0},
      ∀ (G : FiniteGrp.{0}) (K : Subgroup G) [K.Normal],
        Nat.card G = 81 → Nat.card K = 3 → K ≤ Subgroup.center G →
        (¬ ∀ a b : G ⧸ K, a * b = b * a) → ∃ i, Nonempty (G ≃* f i) := by
  classical
  let HasChart (k : Fin 2 × Fin 3 × Fin 3 × Fin 3 × Fin 3) (G : FiniteGrp.{0}) :=
    ∃ x y z w : G, orderEightyOneChartRel k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 x y z w ∧
      Function.Bijective (orderEightyOneWord x y z w)
  let model (k : Fin 2 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
    if h : ∃ G, HasChart k G then h.choose else FiniteGrp.of PUnit
  refine ⟨model, fun G K _ hG hK hcentral hnc => ?_⟩
  obtain ⟨a, b, c, p, q, x, y, z, w, hrel, hbij⟩ :=
    orderEightyOne_nonabelian_chart_exists K hG hK hcentral hnc
  let k := (a, b, c, p, q)
  have h : ∃ G, HasChart k G := ⟨G, x, y, z, w, hrel, hbij⟩
  have hmodel : HasChart k (model k) := by
    simpa only [model, dite_eq_left h] using h.choose_spec
  obtain ⟨x', y', z', w', hrel', hbij'⟩ := hmodel
  exact ⟨k, orderEightyOne_mulEquiv_of_chart a b c p q x y z w x' y' z' w'
    hrel hbij hrel' hbij'⟩

end Erdos1160

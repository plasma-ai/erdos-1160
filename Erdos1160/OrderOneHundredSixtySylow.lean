module

public import Erdos1160.BinaryFrattiniOddActions
public import Erdos1160.OrderFiveOrbitSixteen
public import Erdos1160.SmallPrimeCoreQuotient
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Sylow subgroups at order 160

If neither Sylow subgroup is normal, the Sylow two core has order
sixteen. A Sylow five subgroup acts freely on its nonidentity elements,
and its normalizer is a complement of order ten.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory

/-- At order 160 the two nonnormal Sylow subgroups give a split group with
kernel of order sixteen and a nontrivial order-five action in the complement. -/
theorem order_one_hundred_sixty_mixed_split {G : FiniteGrp.{0}} (hG : Nat.card G = 160)
    (h5 : ¬ HasNormalPrime 5 G) (h2 : ¬ HasNormalSylowTwo G) :
    ∃ (K Q : FiniteGrp.{0}), Nat.card K = 16 ∧ Nat.card Q = 10 ∧
      ∃ φ : Q →* MulAut K, (∃ r : Q, orderOf r = 5 ∧ φ r ≠ 1) ∧
        Nonempty (G ≃* K ⋊[φ] Q) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 5 G := default
  let T : Sylow 2 G := default
  let K := T.normalCore
  let H := Subgroup.normalizer (P : Set G)
  have hP : Nat.card P = 5 ∧ P.index = 32 :=
    sylow_card_index_of_card_eq_two_pow_mul_prime P (a := 5) (by decide) hG
  have hcount : Nat.card (Sylow 5 G) = 16 := by
    have hdiv : Nat.card (Sylow 5 G) ∣ 2 ^ 5 := by
      simpa only [hP.2, Nat.reducePow] using P.card_dvd_index
    obtain ⟨d, hd, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    have hm := card_sylow_modEq_one (p := 5) (G := G)
    change Nat.card (Sylow 5 G) % 5 = 1 at hm
    rw [he] at hm
    have hdne : d ≠ 0 := by
      intro h
      rw [h, pow_zero] at he
      let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp he.le
      exact h5 ⟨P, P.normal_of_subsingleton, hP.1⟩
    have hde : d = 4 := by interval_cases d <;> norm_num at *
    simpa only [hde, Nat.reducePow] using he
  have hHidx : H.index = 16 := P.card_eq_index_normalizer.symm.trans hcount
  have hH : Nat.card H = 10 := by
    have hh := H.card_mul_index
    rw [hHidx, hG] at hh
    omega
  obtain ⟨b, _, hb, _, hcore, _⟩ := small_prime_sylow_core_quotient_generators T
    (p := 5) (a := 5) (Or.inl rfl) hG (fun h => h2 ⟨T, h⟩)
  have hK : Nat.card K = 16 ∨ Nat.card K = 8 := by
    rcases hb with rfl | rfl
    · exact Or.inl hcore
    · exact Or.inr hcore
  have hnKH : ¬ K ≤ H := by
    intro h
    have hd := Subgroup.card_dvd_of_le h
    rw [hH] at hd
    rcases hK with hK | hK <;> rw [hK] at hd <;> norm_num at hd
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := P) 5 (by rw [hP.1])
  have hrG : orderOf (r : G) = 5 := (Subgroup.orderOf_coe r).trans hr
  have hgen : Subgroup.zpowers (r : G) = (P : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr r.property) (by
      rw [Nat.card_zpowers, hrG, show Nat.card (P : Subgroup G) = 5 from hP.1])
  let c : G →* MulAut K := MulAut.conjNormal
  have ha : c (r : G) ≠ 1 := by
    intro he
    apply hnKH
    refine le_trans ?_ (Subgroup.centralizer_le_normalizer (P : Set G))
    change K ≤ Subgroup.centralizer ((P : Subgroup G) : Set G)
    rw [← hgen, Subgroup.le_centralizer_iff, Subgroup.zpowers_le]
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    have hx' := congrArg (fun e : MulAut K => (e (⟨x, hx⟩ : K) : G)) he
    change (r : G) * x * (r : G)⁻¹ = x at hx'
    exact (mul_inv_eq_iff_eq_mul.mp hx').symm
  have haorder : orderOf (c (r : G)) = 5 := by
    apply orderOf_eq_prime _ ha
    have hr5 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hrG)
    rw [← map_pow, hr5, map_one]
  have hK16 : Nat.card K = 16 := hK.resolve_right fun he => by
    let : Finite (MulAut K) := Finite.of_injective
      (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
    exact five_not_dvd_card_mulAut_order_eight he
      (haorder ▸ orderOf_dvd_natCard (c (r : G)))
  have hKP : Disjoint K (P : Subgroup G) :=
    Subgroup.disjoint_of_coprime_natCard (by rw [hK16, show Nat.card (P : Subgroup G) = 5 from hP.1]; decide)
  have hKH : Disjoint K H := by
    apply Subgroup.disjoint_def.mpr
    intro x hx hxH
    have hconj : x * (r : G) * x⁻¹ ∈ (P : Subgroup G) :=
      (Subgroup.mem_normalizer_iff.mp hxH (r : G)).mp r.property
    have hcP : x * (r : G) * x⁻¹ * (r : G)⁻¹ ∈ (P : Subgroup G) :=
      P.toSubgroup.mul_mem hconj (P.toSubgroup.inv_mem r.property)
    have hcK : x * (r : G) * x⁻¹ * (r : G)⁻¹ ∈ K := by
      simpa only [mul_assoc] using
        K.mul_mem hx ((inferInstance : K.Normal).conj_mem _ (K.inv_mem hx) (r : G))
    have hc := Subgroup.disjoint_def.mp hKP hcK hcP
    have hcomm : x * (r : G) = (r : G) * x := by
      have he := mul_inv_eq_one.mp hc
      exact mul_inv_eq_iff_eq_mul.mp he
    have hfix : c (r : G) (⟨x, hx⟩ : K) = ⟨x, hx⟩ := by
      apply Subtype.ext
      change (r : G) * x * (r : G)⁻¹ = x
      rw [← hcomm, mul_inv_cancel_right]
    exact congrArg Subtype.val (five_aut_of_sixteen_fixed_free hK16 _ haorder _ hfix)
  have hcomp : K.IsComplement' H :=
    Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [hK16, hH, hG]) hKH
  let φ := K.normalizerMonoidHom.comp (Subgroup.inclusion
    (K.normalizer_eq_top ▸ le_top : H ≤ Subgroup.normalizer (K : Set G)))
  let s : H := ⟨r, Subgroup.le_normalizer r.property⟩
  exact ⟨FiniteGrp.of K, FiniteGrp.of H, hK16, hH, φ,
    ⟨s, (Subgroup.orderOf_coe s).symm.trans hrG, ha⟩,
    ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm⟩⟩

/--
info: 'Erdos1160.order_one_hundred_sixty_mixed_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_one_hundred_sixty_mixed_split

end Erdos1160

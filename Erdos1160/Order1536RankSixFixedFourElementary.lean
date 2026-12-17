module

public import Erdos1160.Order1536RankSixFixedFourCentral
import Erdos1160.CentralSquareKernel
import Erdos1160.FrattiniQuotientStructure
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The rank-six Frattini subgroup with four rotation-fixed elements

The order-four Frattini subgroup cannot be cyclic. If it were cyclic,
the rotation would fix it pointwise. Modulo its involutions, the group
is abelian and the product of the three rotated lifts forces every
square to vanish.
-/

@[expose] public section

open scoped commutatorElement

namespace Erdos1160

/-- An order-256 kernel of rank six with four rotation-fixed elements has
elementary abelian Frattini subgroup. -/
theorem order256_rank_six_frattini_sq_eq_one_of_four_fixed
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 6)
    (a : MulAut N) (ha : orderOf a = 3) (hfix : Nat.card {x : N // a x = x} = 4)
    (z : frattini N) : z ^ 2 = 1 := by
  by_contra hz
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := frattini N
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hF : Nat.card F = 4 := by
    have hc := F.card_eq_card_quotient_mul_card_subgroup
    rw [hN, card_frattini_quotient_two_pow_rank hp, hr] at hc
    omega
  have hord4 : orderOf z = 4 := by
    have hd : orderOf z ∣ 2 ^ 2 := by
      rw [show (2 : ℕ) ^ 2 = 4 by decide, ← hF]
      exact orderOf_dvd_natCard z
    have hn : ¬ orderOf z ∣ 2 := fun h => hz (orderOf_dvd_iff_pow_eq_one.mp h)
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    interval_cases k <;> first | exact (hn (hk' ▸ (by decide))).elim | exact hk'
  let : IsCyclic F := isCyclic_of_orderOf_eq_card z (hord4.trans hF.symm)
  let A := (a.subgroupMap F).trans (MulEquiv.subgroupCongr
    (Subgroup.characteristic_iff_map_eq.mp (inferInstance : F.Characteristic) a))
  have ha3 : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
  have hA3 : A ^ 3 = 1 := by
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    change a (a (a (y : N))) = y
    rw [show a ^ 3 = a * (a * a) by rw [pow_succ', pow_two]] at ha3
    exact DFunLike.congr_fun ha3 (y : N)
  have hA : A = 1 := by
    have hcard : Nat.card (MulAut F) = 2 := by rw [IsCyclic.card_mulAut, hF]; decide
    have h2 : orderOf A ∣ 2 := hcard ▸ orderOf_dvd_natCard A
    have h3 := orderOf_dvd_iff_pow_eq_one.mpr hA3
    have h1 : orderOf A ∣ 1 := (by decide : Nat.gcd 2 3 = 1) ▸ Nat.dvd_gcd h2 h3
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
  let Fix := a.toMonoidHom.eqLocus (MonoidHom.id N)
  have hFle : F ≤ Fix := by
    intro x hx
    exact congrArg Subtype.val (DFunLike.congr_fun hA (⟨x, hx⟩ : F))
  have hEq : F = Fix := Subgroup.eq_of_le_of_card_ge hFle (hF.trans hfix.symm).ge
  have hcent : F ≤ Subgroup.center N :=
    order256_rank_six_frattini_central_of_four_fixed hN hr a ha hfix
  let H := (centralSubgroupSquare hcent).ker.map F.subtype
  have hH (x : N) : x ∈ H ↔ x ∈ F ∧ x ^ 2 = 1 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hs⟩
      exact ⟨⟨x, hx⟩, hs, rfl⟩
  let : H.Normal := Subgroup.normal_of_le_center (fun x hx => hcent ((hH x).mp hx).1)
  let p := QuotientGroup.mk' H
  let q := QuotientGroup.mk' F
  let u := frattiniQuotientMulAut N a
  have hLayer : exponentTwoLayer (⊤ : Subgroup N) = F := exponentTwoLayer_top_eq_frattini hp
  have hsqF (x : N) : x ^ 2 ∈ F := hLayer ▸ square_mem_exponentTwoLayer (Subgroup.mem_top x)
  have hpow4 (x : N) (hx : x ∈ F) : x ^ 4 = 1 := by
    have hh := pow_card_eq_one' (x := (⟨x, hx⟩ : F))
    rw [hF] at hh
    exact congrArg Subtype.val hh
  have hsqH (x : N) (hx : x ∈ F) : x ^ 2 ∈ H := by
    apply (hH _).mpr
    use F.pow_mem hx 2
    rw [← pow_mul]
    exact hpow4 x hx
  have hPc (x y : N) : Commute (p x) (p y) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    have hcc (v w : N) : ⁅v, w⁆ ∈ exponentTwoLayer (⊤ : Subgroup N) :=
      (le_sup_left : ⁅(⊤ : Subgroup N), ⊤⁆ ≤ exponentTwoLayer (⊤ : Subgroup N))
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top v) (Subgroup.mem_top w))
    exact (hH _).mpr ⟨hLayer ▸ hcc x y,
      commutator_sq_eq_one_of_central_exponentTwoLayer (hLayer.symm ▸ hcent) x y⟩
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  have hcomm (v w : N ⧸ F) : v * w = w * v := by
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have hnorm (x : N) : x * a x * a (a x) ∈ F := by
    let t := q x * u (q x) * u (u (q x))
    have ht : u t = t := by
      have hcube : u (u (u (q x))) = q x := by
        have he : u ^ 3 = 1 := by rw [← map_pow, ha3, map_one]
        rw [show u ^ 3 = u * (u * u) by rw [pow_succ', pow_two]] at he
        exact DFunLike.congr_fun he (q x)
      dsimp only [t]
      rw [map_mul, map_mul, hcube, mul_assoc (q x)]
      exact hcomm _ _
    obtain ⟨y, hy, hay⟩ := exists_frattini_fixed_lift hp a ha t ht
    have hyF : y ∈ F := hEq.symm ▸ (show y ∈ Fix from hay)
    apply (QuotientGroup.eq_one_iff _).mp
    change q (x * a x * a (a x)) = 1
    rw [map_mul, map_mul]
    change t = 1
    exact hy.symm.trans ((QuotientGroup.eq_one_iff y).mpr hyF)
  have hPa (x : N) : p (a x) ^ 2 = p x ^ 2 := by
    have hfixed : a (x ^ 2) = x ^ 2 := hFle (hsqF x)
    calc
      _ = p ((a x) ^ 2) := (map_pow p _ _).symm
      _ = p (a (x ^ 2)) := congrArg p (map_pow a _ _).symm
      _ = p (x ^ 2) := congrArg p hfixed
      _ = _ := map_pow p _ _
  have hP2 (x : N) : p x ^ 2 = 1 := by
    have hc : p (x * a x * a (a x)) ^ 2 = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (hsqH _ (hnorm x))
    have hcp : Commute (p x * p (a x)) (p (a (a x))) := by
      simpa only [map_mul] using hPc (x * a x) (a (a x))
    rw [map_mul, map_mul, hcp.mul_pow, (hPc x (a x)).mul_pow] at hc
    simp only [hPa] at hc
    have hcube : (p x ^ 2) ^ 3 = 1 := by
      rwa [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
    have hsquare : (p x ^ 2) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (hsqH _ (hsqF x))
    rwa [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hsquare, one_mul] at hcube
  have hker : F ≤ p.ker := hLayer ▸ exponentTwoLayer_top_le_ker p hPc hP2
  have hzH := (QuotientGroup.eq_one_iff (z : N)).mp (MonoidHom.mem_ker.mp (hker z.property))
  exact hz (Subtype.ext ((hH _).mp hzH).2)

/-- The central Frattini subgroup has two binary coordinates in the rank-six case. -/
theorem order256_rank_six_frattini_binary_of_four_fixed
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 6)
    (a : MulAut N) (ha : orderOf a = 3) (hfix : Nat.card {x : N // a x = x} = 4) :
    Nonempty ((frattini N) ≃* Multiplicative (Fin 2 → ZMod 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hF : Nat.card (frattini N) = 4 := by
    have hc := (frattini N).card_eq_card_quotient_mul_card_subgroup
    rw [hN, card_frattini_quotient_two_pow_rank hp, hr] at hc
    omega
  obtain ⟨d, ⟨e⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one
    (order256_rank_six_frattini_sq_eq_one_of_four_fixed hN hr a ha hfix)
  have hcard := (Nat.card_congr e.toEquiv).symm.trans hF
  change Nat.card (Fin d → ZMod 2) = 4 at hcard
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod] at hcard
  have hd : d = 2 := Nat.pow_right_injective (by decide : 1 < 2) hcard
  subst d
  exact ⟨e⟩

end Erdos1160

/-- info: 'Erdos1160.order256_rank_six_frattini_sq_eq_one_of_four_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_six_frattini_sq_eq_one_of_four_fixed

/-- info: 'Erdos1160.order256_rank_six_frattini_binary_of_four_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_six_frattini_binary_of_four_fixed

module

public import Erdos1160.SeedThirteenInverseFusionRows
public import Erdos1160.Order2464And3432Solvable
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.Order1680SimpleNormalizers
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Solvability at order 5148

A three-element centralizing a Sylow eleven subgroup has centralizer of
index thirteen. The resulting faithful action would put the three-element
in the order-22 centralizer of an eleven-cycle.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- In a faithful action of degree less than twice a prime p, every element
commuting with an element of order p has order dividing p times the
factorial of the number of remaining points. -/
theorem orderOf_dvd_centralizer_of_single_prime_cycle
    {G X : Type*} [Group G] [Fintype X] [DecidableEq X] {p k : ℕ}
    (f : G →* Perm X) (hf : Function.Injective f) (hp : p.Prime)
    (hX : Fintype.card X = p + k) (hk : k < p) (x z : G)
    (hx : orderOf x = p) (hcomm : z * x = x * z) : orderOf z ∣ k.factorial * p := by
  have hs : orderOf (f x) = p := (orderOf_injective f hf x).trans hx
  have hcycle : (f x).IsCycle := Perm.isCycle_of_prime_order'
    (hs.symm ▸ hp) (by rw [hX, hs]; omega)
  have htype : (f x).cycleType = {p} := by rw [hcycle.cycleType, ← hcycle.orderOf, hs]
  have hcent : Nat.card (centralizer ({f x} : Set (Perm X))) = k.factorial * p := by
    rw [Perm.nat_card_centralizer, hX, htype]
    simp
  have hmem : f z ∈ centralizer ({f x} : Set (Perm X)) :=
    mem_centralizer_singleton_iff.mpr (by rw [← map_mul, ← map_mul, hcomm])
  have hd := (centralizer ({f x} : Set (Perm X))).orderOf_dvd_natCard hmem
  rwa [orderOf_injective f hf, hcent] at hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem false_of_simple_order5148 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 5148) (hn : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 11 G := default
  obtain ⟨hP, hN₀, hr, hc⟩ := actual_incidence_conditions (p := 11) (a := 468) 0
    (by decide : 2 < 5148) hG (by decide) (by decide) hn P
  have test : ∀ r ∈ (468 : ℕ).divisors, primeSylowIncidenceConditions 0 5148 11 r →
      r = 78 := by decide +kernel
  have hN : Nat.card (normalizer (P : Set G)) = 66 := by rw [hN₀, test _ hr hc]
  obtain ⟨hprod, hd, hgt⟩ := order1680_prime_sylow_centralizer_arithmetic hn P hP
  let f₁ := P.toSubgroup.normalizerMonoidHom
  change Nat.card (centralizer (P : Set G)) * Nat.card f₁.range = _ at hprod
  rw [hN] at hprod
  have hd66 : Nat.card f₁.range ∣ 66 := hprod ▸ dvd_mul_left _ _
  change Nat.card f₁.range ∣ 10 at hd
  change 1 < Nat.card f₁.range at hgt
  have hd2 : Nat.card f₁.range ∣ 2 := Nat.dvd_gcd hd66 hd
  have htwo := ((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left (by omega : Nat.card f₁.range ≠ 1)
  rw [htwo] at hprod
  have hcen : Nat.card (centralizer (P : Set G)) = 33 := by omega
  obtain ⟨z₀, hz₀⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (P : Set G)) 3
    (hcen.symm ▸ (by decide : 3 ∣ 33))
  let z : G := z₀
  have hz : orderOf z = 3 := (Subgroup.orderOf_coe z₀).trans hz₀
  let C := centralizer ({z} : Set G)
  have hPC : P.toSubgroup ≤ C := fun x hx => mem_centralizer_singleton_iff.mpr
    (mem_centralizer_iff.mp z₀.property x hx)
  let L := zpowers z
  have hL : Nat.card L = 3 := (Nat.card_zpowers _).trans hz
  have hpow : IsPGroup 3 L := IsPGroup.of_card (n := 1) (by simpa using hL)
  obtain ⟨T, hLT⟩ := hpow.exists_le_sylow
  have hT : Nat.card T = 9 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 572)
    hG (by decide)).1
  have hcomm : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hT
  have hzT : z ∈ T.toSubgroup := hLT (mem_zpowers z)
  have hTC : T.toSubgroup ≤ C := by
    intro y hy
    exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
      (hcomm.is_comm.comm (⟨y, hy⟩ : T) (⟨z, hzT⟩ : T)))
  have h9 : 9 ∣ Nat.card C := hT ▸ card_dvd_of_le hTC
  have h11 : 11 ∣ Nat.card C := hP ▸ card_dvd_of_le hPC
  have h99 : 99 ∣ Nat.card C := Nat.lcm_dvd h9 h11
  have hCt : C ≠ ⊤ := by
    intro ht
    have hzC : z ∈ center G := mem_center_iff.mpr fun g => by
      apply mem_centralizer_singleton_iff.mp
      change g ∈ C
      rw [ht]
      exact Subgroup.mem_top g
    let : L.Normal := normal_of_le_center (zpowers_le.mpr hzC)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with h | h
    · rw [h, card_bot] at hL
      omega
    · rw [h, card_top, hG] at hL
      omega
  let f := MulAction.toPermHom G (G ⧸ C)
  have hcore : C.normalCore = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal C.normalCore).resolve_right
      (fun h => hCt (top_le_iff.mp (h ▸ C.normalCore_le)))
  have hf : Function.Injective f :=
    (MonoidHom.ker_eq_bot_iff f).mp (C.normalCore_eq_ker.symm.trans hcore)
  have hfac := card_dvd_of_injective f hf
  rw [Nat.card_perm, ← C.index_eq_card, hG] at hfac
  have hindex : 13 ≤ C.index := by
    by_contra! hh
    exact (by decide : ¬ 5148 ∣ Nat.factorial 12) (hfac.trans (Nat.factorial_dvd_factorial (by omega)))
  have hprodC := C.card_mul_index
  rw [hG] at hprodC
  have hcdiv : Nat.card C ∈ (5148 : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨hG ▸ C.card_subgroup_dvd_card, by decide⟩
  have hcases : Nat.card C = 99 ∨ Nat.card C = 198 ∨ Nat.card C = 396 := by
    have testC : ∀ d ∈ (5148 : ℕ).divisors, 99 ∣ d → 13 ≤ 5148 / d →
        d = 99 ∨ d = 198 ∨ d = 396 := by decide +kernel
    apply testC _ hcdiv h99
    rwa [← hprodC, Nat.mul_div_cancel_left _ Nat.card_pos]
  have hbig : Nat.card C = 396 := by
    rcases hcases with h | h | h
    any_goals exact h
    all_goals
      let Q := P.subtype hPC
      have hQ : Nat.card Q = 11 := (Nat.card_congr (subgroupOfEquivOfLe hPC).toEquiv).trans hP
      have hi := Q.card_dvd_index
      rw [Subgroup.index_eq_card_div, hQ, h] at hi
      have h18 : Nat.card (Sylow 11 C) ∣ 18 := hi.trans (by decide)
      have hd1 : Nat.card (Sylow 11 C) = 1 :=
        (by decide +kernel : ∀ r ∈ (18 : ℕ).divisors, r ≡ 1 [MOD 11] → r = 1) _
          (Nat.mem_divisors.mpr ⟨h18, by decide⟩) (card_sylow_modEq_one 11 C)
      let : Subsingleton (Sylow 11 C) := Finite.card_le_one_iff_subsingleton.mp hd1.le
      have hNC : C ≤ normalizer (P : Set G) :=
        (Subgroup.normal_subgroupOf_iff_le_normalizer hPC).mp Q.normal_of_subsingleton
      have hh := card_le_of_le hNC
      rw [hN, h] at hh
      omega
  have hi13 : C.index = 13 := by rw [hbig] at hprodC; omega
  let : Fintype (G ⧸ C) := Fintype.ofFinite _
  have hX : Fintype.card (G ⧸ C) = 13 := by rw [← Nat.card_eq_fintype_card, ← C.index_eq_card, hi13]
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 11 (hP.symm ▸ dvd_rfl)
  have hbad := orderOf_dvd_centralizer_of_single_prime_cycle (k := 2) f hf
    (by decide : Nat.Prime 11) hX (by decide) (x : G) z ((Subgroup.orderOf_coe x).trans hx)
    (mem_centralizer_iff.mp z₀.property x x.property).symm
  exact (by decide : ¬ 3 ∣ (2 : ℕ).factorial * 11) (hz ▸ hbad)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Every group of order 5148 is solvable. -/
theorem isSolvable_of_order5148 (G : FiniteGrp.{0}) (hG : Nat.card G = 5148) : Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := 5148) ?_ G hG
  intro H hd hs
  let : IsSimpleGroup H := hs
  by_contra hn
  by_cases he : Nat.card H = 5148
  · exact false_of_simple_order5148 H he hn
  have hm := SeedThirteen.socleFactoredDivisors_eq 5148 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩
  have hc : ∀ m ∈ SeedThirteen.socleFactoredDivisors 5148, m ≠ 5148 →
      m ∣ 3432 ∨ SeedThirteen.impossibleProper m := by decide +kernel
  rcases hc _ hm he with h | h
  · exact hn (isSolvable_of_dvd_cumulativeTwelveElevenFixedOrder (n := 3432) (by decide +kernel) H h)
  · exact SeedThirteen.impossibleProper_sound h (SeedThirteen.sylowNecessary_of_simple H hn)

/-- There are no nonsolvable isomorphism classes of order 5148. -/
theorem gWith_order5148_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 5148 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 5148 ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hn⟩
    exact hn (isSolvable_of_order5148 G hG)
  simp [gWith, he]

end Erdos1160

/-- info: 'Erdos1160.gWith_order5148_nonsolvable_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order5148_nonsolvable_eq_zero

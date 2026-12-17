module

public import Erdos1160.NormalPrime

import Erdos1160.SylowCore
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.IntervalCases

/-!
# Small Sylow two counts at order 1008

An invariant Sylow two subgroup has a central involution fixed by the
Sylow seven subgroup. With seven Sylow two subgroups, the kernel of
their permutation action instead supplies a normal subgroup of order two.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

private theorem eq_order_two_of_centralizer_seven_card_fourteen
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)] [Fact (Nat.Prime 2)]
    (P : Sylow 7 G) (hP : Nat.card P = 7) (hC : Nat.card (Subgroup.centralizer (P : Set G)) = 14)
    {t s : G} (ht : orderOf t = 2) (hs : orderOf s = 2)
    (htP : t ∈ Subgroup.centralizer (P : Set G)) (hsP : s ∈ Subgroup.centralizer (P : Set G)) :
    s = t := by
  let C := Subgroup.centralizer (P : Set G)
  let tC : C := ⟨t, htP⟩
  let sC : C := ⟨s, hsP⟩
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hPC : (P : Subgroup G) ≤ C := Subgroup.le_centralizer (H := (P : Subgroup G))
  let R := (P : Subgroup G).subgroupOf C
  have hR : Nat.card R = 7 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv).trans hP
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := R) 7 (by rw [hR])
  have hzC : orderOf (z : C) = 7 := (Subgroup.orderOf_coe z).trans hz
  have htC : orderOf tC = 2 := (Subgroup.orderOf_coe tC).symm.trans ht
  have hsC : orderOf sC = 2 := (Subgroup.orderOf_coe sC).symm.trans hs
  have hzt : Commute (z : C) tC := by
    change (z : C) * tC = tC * (z : C)
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp htP (z : C) z.property
  have hgen : orderOf ((z : C) * tC) = Nat.card C := by
    rw [hzt.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hzC, htC]; decide), hzC, htC, hC]
  let : IsCyclic C := isCyclic_of_orderOf_eq_card _ hgen
  let : Fintype C := Fintype.ofFinite C
  have hcard : Nat.card {u : C // orderOf u = 2} = 1 := by
    have htwo : 2 ∣ Fintype.card C := by rw [← Nat.card_eq_fintype_card, hC]; decide
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (IsCyclic.card_orderOf_eq_totient htwo).trans (by decide)
  let : Subsingleton {u : C // orderOf u = 2} :=
    Finite.card_le_one_iff_subsingleton.mp hcard.le
  exact congrArg (fun u : {u : C // orderOf u = 2} => (u.val : G))
    (Subsingleton.elim ⟨sC, hsC⟩ ⟨tC, htC⟩)

private theorem centralizer_order_twenty_eight_obstructs_normalizing_sylow_two
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)] [Fact (Nat.Prime 2)]
    (P : Sylow 7 G) (hP : Nat.card P = 7)
    (S : Sylow 2 G) (hS : Nat.card S = 16) (hn : (P : Subgroup G) ≤ Subgroup.normalizer (S : Set G))
    (t : G) (ht : orderOf t = 2) (htP : t ∈ Subgroup.centralizer (P : Set G))
    (hC : Nat.card (Subgroup.centralizer (P : Set G)) = 14)
    (hCt : Nat.card (Subgroup.centralizer ({t} : Set G)) = 28) : False := by
  let Z := Subgroup.center S
  have hZ : Nat.card Z = 2 ∨ Nat.card Z = 4 ∨ Nat.card Z = 16 := by
    obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow (p := 2) (n := 4) hS (by decide)
    have hle : k ≤ 4 := by
      have hd := Z.card_subgroup_dvd_card
      rw [hk, hS] at hd
      change 2 ^ k ∣ 2 ^ 4 at hd
      exact ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hd)
    have hcases : Nat.card Z = 2 ∨ Nat.card Z = 4 ∨ Nat.card Z = 8 ∨ Nat.card Z = 16 := by
      rw [hk]
      interval_cases k <;> decide
    rcases hcases with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hi := Z.card_mul_index
      rw [h, hS] at hi
      let : IsCyclic (S ⧸ Z) := isCyclic_of_prime_card (p := 2)
        (Z.index_eq_card.symm.trans (by omega))
      let hc : IsMulCommutative S := isMulCommutative_of_isCyclic_quotient_center_self S
      have hz : Z = ⊤ := top_unique fun x _ => Subgroup.mem_center_iff.mpr (fun y => hc.is_comm.comm y x)
      exact Or.inr (Or.inr ((congrArg (fun H : Subgroup S => Nat.card H) hz).trans
        (Subgroup.card_top.trans hS)))
    · exact Or.inr (Or.inr h)
  let act : P →* MulAut S := (S : Subgroup G).normalizerMonoidHom.comp (Subgroup.inclusion hn)
  let actZ : P →* MulAut Z := (MulAut.characteristic Z).comp act
  let : MulDistribMulAction P Z := MulDistribMulAction.compHom Z actZ
  let D := FixedPoints.subgroup P Z
  let j : Z →* G := (S : Subgroup G).subtype.comp Z.subtype
  have hj : Function.Injective j := (S : Subgroup G).subtype_injective.comp Z.subtype_injective
  have hDC : D.map j ≤ Subgroup.centralizer (P : Set G) := by
    rintro _ ⟨z, hz, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have he := congrArg j ((FixedPoints.mem_subgroup P Z z).mp hz ⟨a, ha⟩)
    change a * j z * a⁻¹ = j z at he
    exact mul_inv_eq_iff_eq_mul.mp he
  have hD14 : Nat.card D ∣ 14 := by
    rw [← Subgroup.card_map_of_injective hj, ← hC]
    exact Subgroup.card_dvd_of_le hDC
  have hD16 : Nat.card D ∣ 16 :=
    D.card_subgroup_dvd_card.trans (hS ▸ Z.card_subgroup_dvd_card)
  have hD : Nat.card D = 2 := by
    refine ((Nat.dvd_prime Nat.prime_two).mp (Nat.dvd_gcd hD14 hD16)).resolve_left ?_
    intro h
    have hm : Nat.card Z ≡ Nat.card D [MOD 7] := P.isPGroup'.card_modEq_card_fixedPoints Z
    rw [h] at hm
    rcases hZ with h | h | h
    · exact (by decide : ¬ 2 ≡ 1 [MOD 7]) (h ▸ hm)
    · exact (by decide : ¬ 4 ≡ 1 [MOD 7]) (h ▸ hm)
    · exact (by decide : ¬ 16 ≡ 1 [MOD 7]) (h ▸ hm)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := D) 2 (by rw [hD])
  have hzG : orderOf (j (z : Z)) = 2 :=
    (orderOf_injective j hj (z : Z)).trans ((Subgroup.orderOf_coe z).trans hz)
  have hzt : j (z : Z) = t := eq_order_two_of_centralizer_seven_card_fourteen P hP hC ht hzG htP
    (hDC (Subgroup.mem_map_of_mem j z.property))
  have hle : (S : Subgroup G) ≤ Subgroup.centralizer ({t} : Set G) := by
    intro a ha
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [← hzt]
    exact congrArg (fun u : S => (u : G))
      (Subgroup.mem_center_iff.mp (z : Z).property (⟨a, ha⟩ : S))
  exact (by decide : ¬ 16 ∣ 28) (hS ▸ hCt ▸ Subgroup.card_dvd_of_le hle)

private theorem card_not_dvd_three_of_normal_dvd_one_hundred_forty_four
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]
    (P : Sylow 7 G) (hC : Nat.card (Subgroup.centralizer (P : Set G)) = 14)
    (K : Subgroup G) [K.Normal] (hK : Nat.card K ∣ 144) : ¬ 3 ∣ Nat.card K := by
  intro h3
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let act : P →* MulAut K := MulAut.conjNormal.comp (P : Subgroup G).subtype
  let : MulDistribMulAction P K := MulDistribMulAction.compHom K act
  have hsmul (p : P) (x : K) : ((p • x : K) : G) = (p : G) * x * (p : G)⁻¹ :=
    MulAut.conjNormal_apply (p : G) x
  have hi (R : Sylow 3 K) : R.index ∣ 16 :=
    (((Nat.prime_three.coprime_iff_not_dvd.mpr R.not_dvd_index).symm).pow_right 2).dvd_of_dvd_mul_right
      (R.toSubgroup.index_dvd_card.trans hK)
  let R : Sylow 3 K := default
  have hsnot : ¬ 7 ∣ Nat.card (Sylow 3 K) := fun h =>
    (by decide : ¬ 7 ∣ 16) (h.trans (R.card_dvd_index.trans (hi R)))
  obtain ⟨Q, hQ⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 3 K) hsnot
  have hstable (p : P) (x : K) (hx : x ∈ (Q : Subgroup K)) : p • x ∈ (Q : Subgroup K) := by
    rw [← MulAction.mem_fixedPoints.mp hQ p, Sylow.pointwise_smul_def]
    exact Subgroup.smul_mem_pointwise_smul x p Q hx
  let U : SubMulAction P K := ⟨(Q : Set K), fun p _ hx => hstable p _ hx⟩
  let : MulAction P Q := inferInstanceAs (MulAction P U)
  have hQcard : Nat.card Q = 3 ∨ Nat.card Q = 9 := by
    obtain ⟨a, ha⟩ := Q.isPGroup'.exists_card_eq
    have hd : Nat.card Q ∣ 144 := Q.toSubgroup.card_subgroup_dvd_card.trans hK
    have h₁ : a ≠ 0 := by
      intro h
      have hq := Q.dvd_card_of_dvd_card h3
      rw [ha, h, pow_zero] at hq
      exact Nat.prime_three.not_dvd_one hq
    have h₂ : a ≤ 2 := by
      by_contra! h
      exact (by decide : ¬ 27 ∣ 144) ((pow_dvd_pow 3 h).trans (ha ▸ hd))
    have h₁' : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr h₁
    rw [ha]
    interval_cases a <;> decide
  let f : Q →* G := K.subtype.comp Q.toSubgroup.subtype
  let F := (Subgroup.centralizer (P : Set G)).comap f
  have hfix : (F : Set Q) = MulAction.fixedPoints P Q := by
    ext x
    rw [MulAction.mem_fixedPoints]
    change f x ∈ Subgroup.centralizer (P : Set G) ↔ _
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro hx p
      apply Subtype.ext
      apply Subtype.ext
      change ((p • (x : K) : K) : G) = f x
      rw [hsmul]
      change (p : G) * f x * (p : G)⁻¹ = f x
      rw [hx p p.property, mul_assoc, mul_inv_cancel, mul_one]
    · intro hx p hp
      have h := congrArg (fun y : Q => f y) (hx ⟨p, hp⟩)
      exact mul_inv_eq_iff_eq_mul.mp ((hsmul ⟨p, hp⟩ (x : K)).symm.trans h)
  have hF9 : Nat.card F ∣ 9 := by
    have hd := F.card_subgroup_dvd_card
    rcases hQcard with h | h
    · exact (h ▸ hd).trans (by decide : 3 ∣ 9)
    · exact h ▸ hd
  have hf : Function.Injective f := K.subtype_injective.comp Q.toSubgroup.subtype_injective
  have hF14 : Nat.card F ∣ 14 := by
    have hm : F.map f ≤ Subgroup.centralizer (P : Set G) :=
      Subgroup.map_le_iff_le_comap.mpr le_rfl
    rw [← Subgroup.card_map_of_injective hf, ← hC]
    exact Subgroup.card_dvd_of_le hm
  have hF1 : Nat.card F = 1 := Nat.eq_one_of_dvd_coprimes (by decide) hF9 hF14
  have hmod := P.isPGroup'.card_modEq_card_fixedPoints Q
  rw [← hfix] at hmod
  change Nat.card Q ≡ Nat.card F [MOD 7] at hmod
  rw [hF1] at hmod
  rcases hQcard with h | h
  · exact (by decide : ¬ 3 ≡ 1 [MOD 7]) (h ▸ hmod)
  · exact (by decide : ¬ 9 ≡ 1 [MOD 7]) (h ▸ hmod)

private theorem normal_two_of_seven_sylow_two_order_one_thousand_eight
    (G : FiniteGrp.{0}) [Fact (Nat.Prime 7)] [Fact (Nat.Prime 2)]
    (hG : Nat.card G = 1008) (P : Sylow 7 G) (hP : Nat.card P = 7)
    (t : G) (ht : orderOf t = 2) (htP : t ∈ Subgroup.centralizer (P : Set G))
    (hC : Nat.card (Subgroup.centralizer (P : Set G)) = 14)
    (hn : Nat.card (Sylow 2 G) = 7) : HasNormalPrime 2 G := by
  let f := MulAction.toPermHom G (Sylow 2 G)
  let K := f.ker
  have hN (S : Sylow 2 G) : Nat.card (Subgroup.normalizer (S : Set G)) = 144 := by
    have h := (Subgroup.normalizer (S : Set G)).card_mul_index
    rw [← S.card_eq_index_normalizer, hn, hG] at h
    omega
  let A := Subgroup.zpowers t
  have hA : IsPGroup 2 A := IsPGroup.of_card (n := 1) ((Nat.card_zpowers t).trans ht)
  obtain ⟨S, hS⟩ := hA.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 2 G)
    (by rw [hn]; decide)
  have htS : t • S = S := MulAction.mem_fixedPoints.mp hS ⟨t, Subgroup.mem_zpowers t⟩
  have hnot : S ∉ fixedPoints (P : Subgroup G) (Sylow 2 G) := by
    intro h
    have hle := (P : Subgroup G).sylow_mem_fixedPoints_iff.mp h
    have hd := Subgroup.card_dvd_of_le hle
    rw [hP, hN S] at hd
    exact (by decide : ¬ 7 ∣ 144) hd
  obtain ⟨a, ha⟩ := P.isPGroup'.card_orbit S
  have ha0 : a ≠ 0 := by
    intro h
    have h1 : Nat.card (orbit (P : Subgroup G) S) ≤ 1 := by rw [ha, h, pow_zero]
    exact hnot (subsingleton_orbit_iff_mem_fixedPoints.mp
      ((Set.subsingleton_coe _).mp (Finite.card_le_one_iff_subsingleton.mp h1)))
  have ho7 : Nat.card (orbit (P : Subgroup G) S) = 7 := by
    have hle : Nat.card (orbit (P : Subgroup G) S) ≤ 7 :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hn
    have hge : 7 ≤ Nat.card (orbit (P : Subgroup G) S) := by
      rw [ha]
      exact Nat.le_of_dvd (pow_pos (by decide) a) (dvd_pow_self 7 ha0)
    omega
  have ho : orbit (P : Subgroup G) S = Set.univ :=
    (Set.eq_univ_iff_ncard _).mpr (ho7.trans hn.symm)
  have hfix (Q : Sylow 2 G) : t • Q = Q := by
    obtain ⟨p, rfl⟩ := mem_orbit_iff.mp (ho.symm ▸ Set.mem_univ Q)
    change t • ((p : G) • S) = (p : G) • S
    rw [← mul_smul, ← Subgroup.mem_centralizer_iff.mp htP p p.property, mul_smul, htS]
  have htK : t ∈ K := MonoidHom.mem_ker.mpr (Equiv.ext hfix)
  have hKN : K ≤ Subgroup.normalizer (S : Set G) := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun σ : Equiv.Perm (Sylow 2 G) => σ S) (MonoidHom.mem_ker.mp hg)
  have hK144 : Nat.card K ∣ 144 := hN S ▸ Subgroup.card_dvd_of_le hKN
  have hnot3 := card_not_dvd_three_of_normal_dvd_one_hundred_forty_four P hC K hK144
  have hK16 : Nat.card K ∣ 16 :=
    (((Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm).pow_right 2).dvd_of_dvd_mul_right hK144
  let act : P →* MulAut K := MulAut.conjNormal.comp (P : Subgroup G).subtype
  let : MulDistribMulAction P K := MulDistribMulAction.compHom K act
  let B := FixedPoints.subgroup P K
  have htB : (⟨t, htK⟩ : K) ∈ B := by
    rw [FixedPoints.mem_subgroup]
    intro p
    apply Subtype.ext
    change (p : G) * t * (p : G)⁻¹ = t
    rw [Subgroup.mem_centralizer_iff.mp htP p p.property, mul_assoc, mul_inv_cancel, mul_one]
  let u : B := ⟨⟨t, htK⟩, htB⟩
  let j : B →* G := K.subtype.comp B.subtype
  have hj : Function.Injective j := K.subtype_injective.comp B.subtype_injective
  have hu : orderOf u = 2 :=
    (orderOf_injective j hj u).symm.trans ht
  have hB14 : Nat.card B ∣ 14 := by
    have hmap : Nat.card (B.map K.subtype) = Nat.card B :=
      Subgroup.card_map_of_injective (f := K.subtype) K.subtype_injective
    rw [← hmap, ← hC]
    apply Subgroup.card_dvd_of_le
    rintro _ ⟨x, hx, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro p hp
    have he := congrArg Subtype.val ((FixedPoints.mem_subgroup P K x).mp hx ⟨p, hp⟩)
    change p * (x : G) * p⁻¹ = (x : G) at he
    exact mul_inv_eq_iff_eq_mul.mp he
  have hB16 : Nat.card B ∣ 16 := B.card_subgroup_dvd_card.trans hK16
  have hB2 : Nat.card B = 2 :=
    Nat.dvd_antisymm (Nat.dvd_gcd hB14 hB16) (hu ▸ orderOf_dvd_natCard u)
  have hmod : Nat.card K ≡ Nat.card B [MOD 7] := P.isPGroup'.card_modEq_card_fixedPoints K
  have hKcases : Nat.card K = 2 ∨ Nat.card K = 16 := by
    have hc : ∀ k : Fin 17, (k : ℕ) ∣ 16 → (k : ℕ) ≡ 2 [MOD 7] →
        (k : ℕ) = 2 ∨ (k : ℕ) = 16 := by decide +kernel
    exact hc ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hK16)⟩ hK16 (hB2 ▸ hmod)
  rcases hKcases with h | h
  · exact ⟨K, inferInstance, h⟩
  · let T : Sylow 2 G := Sylow.ofCard K (by rw [h, hG]; decide +kernel)
    let : Unique (Sylow 2 G) := T.unique_of_normal (inferInstanceAs K.Normal)
    have hT : Nat.card (Sylow 2 G) = 1 := Nat.card_unique
    omega

/-- Unless there is a normal subgroup of order two, a centralizer of order
twenty-eight for this involution leaves only twenty-one or sixty-three Sylow
two subgroups. -/
theorem sylow_two_count_or_normal_two_of_order_one_thousand_eight
    (G : FiniteGrp.{0}) [Fact (Nat.Prime 7)] [Fact (Nat.Prime 2)]
    (hG : Nat.card G = 1008) (P : Sylow 7 G) (t : G) (ht : orderOf t = 2)
    (htP : t ∈ Subgroup.centralizer (P : Set G))
    (hC : Nat.card (Subgroup.centralizer (P : Set G)) = 14)
    (hCt : Nat.card (Subgroup.centralizer ({t} : Set G)) = 28) :
    Nat.card (Sylow 2 G) = 21 ∨ Nat.card (Sylow 2 G) = 63 ∨ HasNormalPrime 2 G := by
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 144) hG (by decide)).1
  have hnd : 7 ∣ Nat.card (Sylow 2 G) := by
    by_contra h
    obtain ⟨S, hS⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 2 G) h
    have hS16 : Nat.card S = 16 :=
      (sylow_card_index_of_card_eq_prime_pow_mul S (a := 4) (k := 63) hG (by decide)).1
    exact centralizer_order_twenty_eight_obstructs_normalizing_sylow_two P hP S hS16
      ((P : Subgroup G).sylow_mem_fixedPoints_iff.mp hS) t ht htP hC hCt
  let S : Sylow 2 G := default
  have hidx : (S : Subgroup G).index = 63 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 4) (k := 63) hG (by decide)).2
  have hd : Nat.card (Sylow 2 G) ∣ 63 := hidx ▸ S.card_dvd_index
  have hc : ∀ d : Fin 64, (d : ℕ) ∣ 63 → 7 ∣ (d : ℕ) →
      (d : ℕ) = 21 ∨ (d : ℕ) = 63 ∨ (d : ℕ) = 7 := by decide +kernel
  rcases hc ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hnd with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (normal_two_of_seven_sylow_two_order_one_thousand_eight G hG P hP t ht htP hC h))

end Erdos1160

/-- info: 'Erdos1160.sylow_two_count_or_normal_two_of_order_one_thousand_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sylow_two_count_or_normal_two_of_order_one_thousand_eight

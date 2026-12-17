module

public import Erdos1160.SeedThirteenFullSimpleRows
public import Erdos1160.ConjugacyActionIncidence
import all Erdos1160.CyclicSylowInverseFusion
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order3960RadicalQuotients
import Erdos1160.Order1680SimpleNormalizers
import Erdos1160.EvenInvolutionFixedPoints
import Erdos1160.SylowCore
import Mathlib.Data.Sum.Basic

/-!
# Sylow seventeen subgroups at order 8160
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

local instance order8160PrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem order8160_sylow_seventeen (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 8160) (hn : ¬ Group.IsSolvable G) (P : Sylow 17 G) :
    Nat.card P = 17 ∧ Nat.card (Sylow 17 G) = 120 ∧ Nat.card (normalizer (P : Set G)) = 68 := by
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 480) hG (by decide)
  have ht : ∀ d ∈ (480 : ℕ).divisors, d ≡ 1 [MOD 17] → d = 1 ∨ d = 120 := by decide +kernel
  have hc := (ht _ (Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, by decide⟩)
    (card_sylow_modEq_one 17 G)).resolve_left (false_of_unique_prime_sylow hn P hP)
  have hh := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hc, hG] at hh
  exact ⟨hP, hc, by omega⟩

/-- Every proper subgroup containing a Sylow seventeen subgroup normalizes it. -/
theorem order8160_le_normalizer_of_proper (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 8160) (P : Sylow 17 G) (hP : Nat.card P = 17)
    (H : Subgroup G) (hne : H ≠ ⊤) (hPH : P.toSubgroup ≤ H) : H ≤ normalizer (P : Set G) := by
  let Q := P.subtype hPH
  have hQ : Nat.card Q = 17 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hi := Q.toSubgroup.card_mul_index
  have htot := H.card_mul_index
  rw [hQ] at hi
  rw [← hi, hG, mul_assoc] at htot
  have hmul : Q.index * H.index = 480 := by omega
  have hd := Q.card_dvd_index.trans (show Q.index ∣ 480 from ⟨H.index, hmul.symm⟩)
  have ht : ∀ d ∈ (480 : ℕ).divisors, d ≡ 1 [MOD 17] → d = 1 ∨ d = 120 := by decide +kernel
  rcases ht _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 17 H) with h | h
  · let : Subsingleton (Sylow 17 H) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hPH).mp Q.normal_of_subsingleton
  · have h120 : 120 ∣ Q.index := h ▸ Q.card_dvd_index
    have hle : 120 ≤ Q.index := Nat.le_of_dvd (Nat.pos_of_ne_zero Q.toSubgroup.index_ne_zero_of_finite) h120
    have hs := Nat.mul_le_mul_right H.index hle
    rw [hmul] at hs
    have hcore : H.normalCore = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
        (fun he => hne (top_le_iff.mp (he ▸ H.normalCore_le)))
    let f := MulAction.toPermHom G (G ⧸ H)
    have hf : Function.Injective f :=
      (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hcore)
    have hfac := card_dvd_of_injective f hf
    rw [hG, Nat.card_perm, ← H.index_eq_card] at hfac
    exact ((by decide : ¬ 8160 ∣ Nat.factorial 4) (hfac.trans (Nat.factorial_dvd_factorial (by omega)))).elim

private theorem order8160_self_centralizing (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 8160) (hn : ¬ Group.IsSolvable G) (P : Sylow 17 G) :
    Nat.card (centralizer (P : Set G)) = 17 := by
  classical
  obtain ⟨hP, hS, hN⟩ := order8160_sylow_seventeen G hG hn P
  let N := normalizer (P : Set G)
  let f := P.toSubgroup.normalizerMonoidHom
  obtain ⟨hprod, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hn P hP
  change Nat.card (centralizer (P : Set G)) * Nat.card f.range = _ at hprod
  rw [hN] at hprod
  change Nat.card f.range ∣ 16 at hd
  change 1 < Nat.card f.range at hlt
  have hd68 : Nat.card f.range ∣ 68 := hprod ▸ dvd_mul_left _ _
  have hd4 : Nat.card f.range ∣ 4 := Nat.dvd_gcd hd68 hd
  have ht : ∀ d ∈ (4 : ℕ).divisors, 1 < d → d = 2 ∨ d = 4 := by decide +kernel
  rcases ht _ (Nat.mem_divisors.mpr ⟨hd4, by decide⟩) hlt with he | he
  swap
  · rw [he] at hprod
    omega
  rw [he] at hprod
  have h34 : Nat.card (centralizer (P : Set G)) = 34 := by omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (P : Set G)) 2 (h34.symm ▸ (by decide : 2 ∣ 34))
  let t : G := z
  have ht2 : orderOf t = 2 := (Subgroup.orderOf_coe z).trans hz
  let C := centralizer ({t} : Set G)
  have hPC : P.toSubgroup ≤ C := fun x hx => mem_centralizer_singleton_iff.mpr
    (mem_centralizer_iff.mp z.property x hx)
  have hCt : C ≠ ⊤ := by
    intro he
    have hcenter : t ∈ center G := mem_center_iff.mpr fun g => by
      apply mem_centralizer_singleton_iff.mp
      change g ∈ C
      rw [he]
      exact mem_top g
    let K := zpowers t
    let : K.Normal := normal_of_le_center (zpowers_le.mpr hcenter)
    have hK : Nat.card K = 2 := (Nat.card_zpowers t).trans ht2
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with h | h
    · rw [h, card_bot] at hK; omega
    · rw [h, card_top, hG] at hK; omega
  have hCN := card_le_of_le (order8160_le_normalizer_of_proper G hG P hP C hCt hPC)
  rw [hN] at hCN
  let B := {a : G // IsConj t a ∧ a ∈ N}
  let u : P → N := fun a => ⟨a, P.toSubgroup.le_normalizer a.property⟩
  let v : B → N := fun b => ⟨b.val, b.property.2⟩
  have hin : Function.Injective (Sum.elim u v) := by
    refine Sum.elim_injective.mpr ⟨fun _ _ h => Subtype.ext (congrArg (fun a : N => (a : G)) h),
      fun _ _ h => Subtype.ext (congrArg (fun a : N => (a : G)) h), ?_⟩
    intro a b hab
    obtain ⟨g, hg⟩ := isConj_iff.mp b.property.1
    have horder := (MulAut.conj g).orderOf_eq t
    change orderOf (g * t * g⁻¹) = orderOf t at horder
    rw [hg, ht2] at horder
    have ha : (a : G) = b.val := congrArg Subtype.val hab
    have hdvd := P.toSubgroup.orderOf_dvd_natCard a.property
    rw [ha, horder, hP] at hdvd
    exact (by decide : ¬ 2 ∣ 17) hdvd
  have hB := Nat.card_le_card_of_injective (Sum.elim u v) hin
  rw [Nat.card_sum] at hB
  change Nat.card P.toSubgroup + Nat.card B ≤ Nat.card N at hB
  rw [hP, show Nat.card N = 68 from hN] at hB
  have hmove (g a : G) (Q : Sylow 17 G) : a ∈ normalizer (Q : Set G) ↔
      MulAut.conj g a ∈ normalizer ((g • Q : Sylow 17 G) : Set G) := by
    rw [← Sylow.smul_eq_iff_mem_normalizer, ← Sylow.smul_eq_iff_mem_normalizer]
    have h : MulAut.conj g a • (g • Q) = g • (a • Q) := by
      simp only [MulAut.conj_apply, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
    rw [h]
    exact ((MulAction.toPerm g).injective.eq_iff).symm
  have hinc := card_conjugate_relation_mul_card_centralizer
    (fun (a : G) (Q : Sylow 17 G) => a ∈ normalizer (Q : Set G)) hmove t P
  let X := Sylow 17 G
  let : Fintype X := Fintype.ofFinite X
  have hsize : Nat.card (fixedBy X t) = Nat.card {Q : X // t ∈ normalizer (Q : Set G)} :=
    Nat.card_congr ((Equiv.refl X).subtypeEquiv fun Q =>
      (show t • Q = Q ↔ t ∈ normalizer (Q : Set G) from Sylow.smul_eq_iff_mem_normalizer))
  rw [← hsize, P.stabilizer_eq_normalizer, hN] at hinc
  change Nat.card B * Nat.card C = Nat.card (fixedBy X t) * 68 at hinc
  have h51 : Nat.card B ≤ 51 := by omega
  have hbound := Nat.mul_le_mul h51 hCN
  rw [hinc] at hbound
  have h17 := card_fixedBy_sylow_modEq_one_of_centralizes P hP z.property
  let a := MulAction.toPermHom G X
  have hpow : (a t) ^ 2 = 1 := by rw [← map_pow, ← ht2, pow_orderOf_eq_one, map_one]
  have hsign := sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) a t
  have h4 : Nat.card (fixedBy X t) ≡ Nat.card X [MOD 4] := by
    change Nat.card (Function.fixedPoints (a t)) ≡ Nat.card X [MOD 4]
    simpa only [Nat.card_eq_fintype_card] using card_fixedPoints_modEq_four_of_sign_eq_one (a t) hpow hsign
  change Nat.card (fixedBy X t) % 17 = 1 % 17 at h17
  change Nat.card (fixedBy X t) % 4 = Nat.card X % 4 at h4
  rw [hS] at h4
  omega

private theorem power_mul_seventeen {G : Type*} [Group G] (x : G) (hx : orderOf x = 17)
    (k a : ZMod 17) : x ^ (k * a).val = (x ^ k.val) ^ a.val := by
  rw [← pow_mul]
  apply pow_eq_pow_iff_modEq.mpr
  rw [hx]
  apply (ZMod.natCast_eq_natCast_iff _ _ 17).mp
  simp

/-- The four automizers of a Sylow seventeen subgroup are the fourth roots of unity. -/
theorem exists_order8160_quartic_fusion (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 8160) (hn : ¬ Group.IsSolvable G) :
    ∃ x t : G, orderOf x = 17 ∧ orderOf t = 2 ∧
      (∀ a : ZMod 17, IsConj t (t * x ^ a.val)) ∧
      (∀ a : ZMod 17, a ≠ 0 → Nat.card (centralizer ({x ^ a.val} : Set G)) = 17) ∧
      ∀ a b : ZMod 17, a ≠ 0 → b ≠ 0 →
        (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = 4*a ∨ b = 13*a ∨ b = 16*a) := by
  classical
  let P : Sylow 17 G := default
  obtain ⟨hP, _, hN⟩ := order8160_sylow_seventeen G hG hn P
  let f := P.toSubgroup.normalizerMonoidHom
  obtain ⟨hprod, _, _⟩ := order1680_prime_sylow_centralizer_arithmetic hn P hP
  change Nat.card (centralizer (P : Set G)) * Nat.card f.range = _ at hprod
  have hC := order8160_self_centralizing G hG hn P
  rw [hC, hN] at hprod
  have hfour : Nat.card f.range = 4 := by omega
  obtain ⟨xP, hxP⟩ := exists_prime_orderOf_dvd_card' (G := P) 17 (by rw [hP])
  let x : G := xP
  have hx : orderOf x = 17 := (Subgroup.orderOf_coe xP).trans hxP
  let N := normalizer (P : Set G)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn2⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (hN.symm ▸ (by decide : 2 ∣ 68))
  let t : G := n
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe n).trans hn2
  have hsquare : (f n)^2 = 1 := by rw [← map_pow, ← hn2, pow_orderOf_eq_one, map_one]
  have hn1 : f n ≠ 1 := by
    intro he
    have hker : n ∈ P.toSubgroup.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr he
    rw [Subgroup.normalizerMonoidHom_ker] at hker
    have hd := (centralizer (P : Set G)).orderOf_dvd_natCard (show t ∈ centralizer (P : Set G) from hker)
    rw [ht, hC] at hd
    exact (by decide : ¬ 2 ∣ 17) hd
  have hcos (a : ZMod 17) : IsConj t (t * x ^ a.val) := by
    let b : P := (xP ^ a.val)^9
    have hi := prime_automorphism_eq_inv_of_square_eq_one hP (f n) hsquare hn1 b
    have hc : t * (b : G) * t⁻¹ = (b : G)⁻¹ := congrArg Subtype.val hi
    have hb : (b : G)^2 = x ^ a.val := by
      change ((x ^ a.val)^9)^2 = x ^ a.val
      have he : (x ^ a.val)^17 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, show x ^ 17 = 1 from hx ▸ pow_orderOf_eq_one x, one_pow]
      rw [← pow_mul, show 9*2 = 17+1 by decide, pow_add, he, one_mul, pow_one]
    have hc' : (b : G)⁻¹ * t = t * b := by rw [← hc, mul_assoc, inv_mul_cancel, mul_one]
    exact isConj_iff.mpr ⟨(b : G)⁻¹, by rw [inv_inv, hc', mul_assoc, ← pow_two, hb]⟩
  let e (a : ZMod 17) : P := xP ^ a.val
  have he : Function.Bijective e := (Nat.bijective_iff_injective_and_card e).mpr
    ⟨power_injective xP hxP, (Nat.card_zmod 17).trans hP.symm⟩
  choose k hk using fun v : f.range => he.surjective (v.val xP)
  have hact (v : f.range) (a : ZMod 17) : v.val (e a) = e (k v * a) := by
    change v.val (xP ^ a.val) = xP ^ (k v * a).val
    rw [map_pow, ← hk v, power_mul_seventeen xP hxP]
  have hp4 (v : f.range) : (k v)^4 = 1 := by
    have hp : v.val ^ 4 = 1 := by
      have hh := pow_card_eq_one' (x := v)
      rw [hfour] at hh
      exact congrArg Subtype.val hh
    have h := congrArg (fun u : MulAut P => u (e 1)) hp
    change (v.val ^ 4) (e 1) = (1 : MulAut P) (e 1) at h
    simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply] at h
    rw [hact, hact, hact, hact] at h
    simpa [pow_succ, mul_assoc] using he.injective h
  let U := {s : ZMod 17 // s^4 = 1}
  let lift (v : f.range) : U := ⟨k v, hp4 v⟩
  have hcard : Nat.card U = 4 := by
    change Nat.card {s : ZMod 17 // s^4 = 1} = 4
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hlift : Function.Bijective lift := by
    apply (Nat.bijective_iff_injective_and_card lift).mpr
    refine ⟨?_, hfour.trans hcard.symm⟩
    intro v w heq
    have hk' : k v = k w := congrArg Subtype.val heq
    apply Subtype.ext
    apply MulEquiv.ext
    intro y
    obtain ⟨a, rfl⟩ := he.surjective y
    rw [hact, hact, hk']
  have hspan (a : ZMod 17) (ha : a ≠ 0) := power_generates P.toSubgroup hP x xP.property hx a ha
  have hcases : ∀ s : ZMod 17, s^4 = 1 ↔ s = 1 ∨ s = 4 ∨ s = 13 ∨ s = 16 := by decide +kernel
  refine ⟨x, t, hx, ht, hcos, ?_, ?_⟩
  · intro a ha
    have heq : centralizer ({x ^ a.val} : Set G) = centralizer (P.toSubgroup : Set G) := by
      rw [← hspan a ha, zpowers_eq_closure, centralizer_closure]
    rwa [heq]
  intro a b ha hb
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    have hh : MulAut.conj g (x ^ a.val) = x ^ b.val := hg
    have hgn : g ∈ normalizer (P : Set G) := by
      apply mem_normalizer_iff_map_conj_eq.mpr
      calc
        P.toSubgroup.map (MulAut.conj g).toMonoidHom =
            (zpowers (x ^ a.val)).map (MulAut.conj g).toMonoidHom :=
          congrArg (fun H : Subgroup G => H.map (MulAut.conj g).toMonoidHom) (hspan a ha).symm
        _ = zpowers (x ^ b.val) := by rw [MonoidHom.map_zpowers]; exact congrArg zpowers hh
        _ = P.toSubgroup := hspan b hb
    let n : normalizer (P : Set G) := ⟨g, hgn⟩
    let v := f.rangeRestrict n
    have hm : MulAut.conj g (x ^ a.val) = x ^ (k v * a).val := congrArg Subtype.val (hact v a)
    have heq := (power_injective x hx) (hh.symm.trans hm)
    rcases (hcases _).mp (hp4 v) with h | h | h | h
    · exact Or.inl (by simpa only [h, one_mul] using heq)
    · exact Or.inr (Or.inl (by simpa only [h] using heq))
    · exact Or.inr (Or.inr (Or.inl (by simpa only [h] using heq)))
    · exact Or.inr (Or.inr (Or.inr (by simpa only [h] using heq)))
  · intro h
    have hmove (s : ZMod 17) (hs : s^4 = 1) : IsConj (x ^ a.val) (x ^ (s*a).val) := by
      obtain ⟨v, hv⟩ := hlift.surjective (⟨s, hs⟩ : U)
      obtain ⟨n, hn'⟩ := v.property
      have hk' : k v = s := congrArg Subtype.val hv
      have hh := hact v a
      rw [← hn', hk'] at hh
      exact isConj_iff.mpr ⟨n.val, congrArg Subtype.val hh⟩
    rcases h with rfl | rfl | rfl | rfl
    · exact IsConj.refl _
    · exact hmove 4 (by decide)
    · exact hmove 13 (by decide)
    · exact hmove 16 (by decide)

end Erdos1160

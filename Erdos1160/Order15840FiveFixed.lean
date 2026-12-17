module

public import Erdos1160.Order15840AffineNormalizer
public import Erdos1160.Order7920FixedSylow
import all Erdos1160.ElevenCycleNormalizerTwelve
import all Erdos1160.Order1040SylowFixedPoints
import Erdos1160.PrimeInvertingOrbitFixedPoints
import Erdos1160.Order1680SimpleNormalizers

@[expose] public section

open Subgroup MulAction Equiv

namespace Erdos1160.Order15840

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem centralizer_eleven (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G) :
    Nat.card (centralizer (P : Set G)) ∣ 11 := by
  let N := normalizer (P : Set G)
  obtain ⟨m⟩ := normalizer_model hG hns P
  let f := Order7920.CycleNormalizer.subtype.comp m.symm.toMonoidHom
  have hf : Function.Injective f := Order7920.CycleNormalizer.subtype_injective.comp m.symm.injective
  let B := P.toSubgroup.subgroupOf N
  have hB : Nat.card B = 11 := (Nat.card_congr (subgroupOfEquivOfLe P.le_normalizer).toEquiv).trans (eleven hG hns P).1
  let C := centralizer (P : Set G)
  let K := C.subgroupOf N
  have hK : Nat.card K = Nat.card C := Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (P : Set G))).toEquiv
  have hle : K.map f ≤ centralizer ((B.map f : Subgroup _) : Set _) := by
    rintro _ ⟨x,hx,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [←map_mul,←map_mul]
    exact congrArg f (Subtype.ext (mem_centralizer_iff.mp (show (x : G) ∈ C from hx) (y : G) hy))
  have hdiv := (card_dvd_of_le hle).trans (card_centralizer_eleven_subgroup_dvd (by decide) (B.map f)
    ((card_map_of_injective hf).trans hB))
  rwa [card_map_of_injective hf,hK] at hdiv

theorem eleven_orbits (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G) :
    Nat.card (orbitRel.Quotient P.toSubgroup (Sylow 11 G)) = 14 := by
  have h11 := eleven hG hns P
  have hcard := card_eq_one_add_prime_mul_orbitQuotient_sub_one (by decide : Nat.Prime 11) h11.1
    (card_fixedPoints_sylow_self P)
  rw [h11.2.1] at hcard
  omega

private theorem fixed_le_fourteen (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G)
    {q : G} (hq : orderOf q = 5) (hqP : q ∈ normalizer (P : Set G)) :
    Nat.card (fixedBy (Sylow 11 G) q) ≤ 14 := by
  let X := Sylow 11 G
  let code (x : fixedBy X q) : orbitRel.Quotient P.toSubgroup X := Quotient.mk'' (x : X)
  have h11 := (eleven hG hns P).1
  have hqC : q ∉ centralizer (P : Set G) := fun h =>
    (by decide : ¬ 5 ∣ 11) ((hq ▸ (centralizer (P : Set G)).orderOf_dvd_natCard h).trans (centralizer_eleven hG hns P))
  have hgen (b : P) (hb : b ≠ 1) : zpowers (b : G) = P.toSubgroup := by
    have h1 : (b : G) ≠ 1 := fun h => hb (Subtype.ext h)
    have hprime := ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp ((P.toSubgroup.orderOf_dvd_natCard b.property).trans (dvd_of_eq h11))).resolve_left
      (fun h => h1 (orderOf_eq_one_iff.mp h))
    exact eq_of_le_of_card_ge (zpowers_le.mpr b.property) (by rw [Nat.card_zpowers,hprime,h11])
  have hinj : Function.Injective code := by
    intro x y h
    obtain ⟨a,ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact' h))
    by_cases hone : a = 1
    · exact Subtype.ext (by simpa [hone] using ha.symm)
    let f := P.toSubgroup.normalizerMonoidHom ⟨q,hqP⟩
    have hf : f a ≠ a := by
      intro he
      have hh : q ∈ centralizer ({(a : G)} : Set G) := mem_centralizer_singleton_iff.mpr
        (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val he))
      apply hqC
      rw [← show (zpowers (a : G) : Set G) = (P : Set G) from congrArg SetLike.coe (hgen a hone),
        zpowers_eq_closure,centralizer_closure]
      exact hh
    let b := a⁻¹ * f a
    have hb : b ≠ 1 := fun he => hf (inv_mul_eq_one.mp he).symm
    have hx := mem_fixedBy.mp x.property
    have hy := mem_fixedBy.mp y.property
    have he : (f a) • (y : X) = x.val := by
      change (q * (a : G) * q⁻¹) • (y : X) = x.val
      rw [mul_smul,mul_smul,show q⁻¹ • (y : X) = y.val from inv_smul_eq_iff.mpr hy.symm]
      change q • (a • (y : X)) = x.val
      rw [ha,hx]
    have hby : b • (y : X) = y.val := by
      change (a⁻¹ * f a) • (y : X) = _
      rw [mul_smul,he,← ha,inv_smul_smul]
    have hPN : P.toSubgroup ≤ normalizer (y.val : Set G) := (hgen b hb) ▸ zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp hby)
    have hh := P.isPGroup'.inf_normalizer_sylow y.val
    rw [inf_of_le_left hPN] at hh
    have hPy : P = y.val := Sylow.ext (P.is_maximal' y.val.isPGroup' (hh.le.trans inf_le_right)).symm
    have hop : a • (y : X) = y.val := Sylow.smul_eq_iff_mem_normalizer.mpr (hPy ▸ P.le_normalizer a.property)
    exact Subtype.ext (ha.symm.trans hop)
  exact (Nat.card_le_card_of_injective code hinj).trans_eq (eleven_orbits hG hns P)

set_option maxHeartbeats 600000 in
theorem fixed_four (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G)
    (W : Sylow 5 G) {q : G} (hq : orderOf q = 5) (hqW : zpowers q = W.toSubgroup)
    (hqP : q ∈ normalizer (P : Set G))
    (hcase : Nat.card (Sylow 5 G) = 66 ∨ Nat.card (Sylow 5 G) = 396) :
    Nat.card (fixedBy (Sylow 11 G) q) = 4 := by
  have hh : fixedBy (Sylow 11 G) q = fixedPoints W.toSubgroup (Sylow 11 G) := by
    ext R
    constructor
    · intro h
      apply mem_fixedPoints.mpr
      intro w
      exact smul_eq_self_of_mem_zpowers (show (w : G) ∈ zpowers q by rw [hqW]; exact w.property) (mem_fixedBy.mp h)
    · intro h
      exact mem_fixedBy.mpr (mem_fixedPoints.mp h (⟨q,show q ∈ W.toSubgroup by rw [← hqW]; exact mem_zpowers _⟩ : W))
  have hp : P ∈ fixedPoints W.toSubgroup (Sylow 11 G) := hh ▸ mem_fixedBy.mpr (Sylow.smul_eq_iff_mem_normalizer.mpr hqP)
  have hd := Order7920.fixedPoints_card_dvd_normalizer W P hp
  have hd240 : Nat.card (fixedPoints W.toSubgroup (Sylow 11 G)) ∣ 240 := by
    rw [(five hG hns W).2.2] at hd
    rcases hcase with h | h <;> rw [h] at hd
    · exact hd
    · exact hd.trans (by decide)
  have hm := W.isPGroup'.card_modEq_card_fixedPoints (α := Sylow 11 G)
  rw [← hh,(eleven hG hns P).2.1] at hm
  rw [← hh] at hd240
  have hle := fixed_le_fourteen hG hns P hq hqP
  have test : ∀ d ∈ (240 : ℕ).divisors, d ≤ 14 → 144 ≡ d [MOD 5] → d = 4 := by decide +kernel
  exact test _ (Nat.mem_divisors.mpr ⟨hd240,by decide⟩) hle hm

end Erdos1160.Order15840

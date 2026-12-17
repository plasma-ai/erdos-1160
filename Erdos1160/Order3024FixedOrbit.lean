module

public import Erdos1160.Order3024MarkedImage
public import Mathlib.GroupTheory.GroupAction.FixedPoints

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

/-- When a cyclic subgroup of order three is Sylow in a point stabilizer,
its normalizer is transitive on its fixed points. -/
theorem order3024_fixedBy_eq_normalizer_orbit {G X : Type*} [Group G] [Finite G]
    [MulAction G X] (a : X) (d : G) (hd : orderOf d = 3) (ha : d • a = a)
    (ht : ∀ x : X, ∃ g : G, g • a = x)
    (hS : Nat.card (stabilizer G a) = 84) :
    orbit (normalizer (zpowers d : Set G)) a = fixedBy X d := by
  let D := zpowers d
  let W := normalizer (D : Set G)
  let H := stabilizer G a
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    have hg : (g : G)⁻¹ * d * (g : G) ∈ D := by
      simpa only [inv_inv] using
        (mem_normalizer_iff.mp (W.inv_mem g.property) d).mp (mem_zpowers d)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hg
    have hf : ((g : G)⁻¹ * d * (g : G)) • a = a := by
      rw [← hk]
      exact mem_fixedBy.mp (mem_fixedBy_zpow (mem_fixedBy.mpr ha) k)
    change d • ((g : G) • a) = (g : G) • a
    calc
      _ = (g : G) • (((g : G)⁻¹ * d * (g : G)) • a) := by
        simp only [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
      _ = _ := congrArg ((g : G) • ·) hf
  · intro hx
    obtain ⟨g, hg⟩ := ht x
    let v := (MulAut.conj g⁻¹) d
    have hvword : v = g⁻¹ * d * g := by
      simp only [v, MulAut.conj_apply, inv_inv]
    have hv : v ∈ H := by
      apply mem_stabilizer_iff.mpr
      rw [hvword, mul_smul, mul_smul, hg, mem_fixedBy.mp hx, ← hg, inv_smul_smul]
    let uH : H := ⟨d, mem_stabilizer_iff.mpr ha⟩
    let vH : H := ⟨v, hv⟩
    have hdu : orderOf uH = 3 := (Subgroup.orderOf_coe uH).symm.trans hd
    have hdv : orderOf vH = 3 :=
      (Subgroup.orderOf_coe vH).symm.trans (((MulAut.conj g⁻¹).orderOf_eq d).trans hd)
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hpow : 3 ^ (Nat.card H).factorization 3 = 3 := by
      rw [show Nat.card H = 84 from hS]
      decide +kernel
    let A := Sylow.ofCard (zpowers uH) ((Nat.card_zpowers _).trans (hdu.trans hpow.symm))
    let B := Sylow.ofCard (zpowers vH) ((Nat.card_zpowers _).trans (hdv.trans hpow.symm))
    obtain ⟨b, hb⟩ := exists_smul_eq H A B
    have hm := congrArg (fun P : Sylow 3 H => (P : Subgroup H)) hb
    change (zpowers uH).map (MulAut.conj b).toMonoidHom = zpowers vH at hm
    rw [MonoidHom.map_zpowers] at hm
    have hc := congrArg (Subgroup.map H.subtype) hm
    simp only [MonoidHom.map_zpowers] at hc
    have hbu : H.subtype ((MulAut.conj b).toMonoidHom uH) =
        (b : G) * d * (b : G)⁻¹ := by
      calc
        _ = MulAut.conj (b : G) (uH : G) := MulAut.coe_conj_apply b uH
        _ = _ := MulAut.conj_apply (b : G) d
    have hbv : H.subtype vH = g⁻¹ * d * g := hvword
    rw [hbu, hbv] at hc
    have he : (zpowers d).map (MulAut.conj (g * (b : G))).toMonoidHom = zpowers d := by
      rw [MonoidHom.map_zpowers]
      change zpowers (g * (b : G) * d * (g * (b : G))⁻¹) = zpowers d
      have h := congrArg (Subgroup.map (MulAut.conj g).toMonoidHom) hc
      simp only [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h
      calc
        _ = zpowers (g * ((b : G) * d * (b : G)⁻¹) * g⁻¹) := by
          simp only [mul_inv_rev, mul_assoc]
        _ = zpowers (g * (g⁻¹ * d * g) * g⁻¹) := h
        _ = _ := by simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
    refine ⟨⟨g * (b : G), mem_normalizer_iff_map_conj_eq.mpr he⟩, ?_⟩
    change (g * (b : G)) • a = x
    rw [mul_smul, mem_stabilizer_iff.mp b.property, hg]

end Erdos1160

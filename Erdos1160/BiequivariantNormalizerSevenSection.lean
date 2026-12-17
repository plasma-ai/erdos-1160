module

public import Erdos1160.BiequivariantHallSection
public import Erdos1160.PrimeLiftIntertwiner

import Mathlib.Tactic.Group

/-!
# Sections for a Sylow seven normalizer of order twenty-one
-/

@[expose] public section

namespace Erdos1160

local instance biequivariantNormalizerPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance biequivariantNormalizerPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem card_intersection_conjugate_normalizer_seven_eq_one_or_three
    {Q : Type*} [Group Q] [Finite Q] (P : Sylow 7 Q) (hP : Nat.card P = 7)
    (hH : Nat.card (Subgroup.normalizer (P : Set Q)) = 21)
    (x : Q) (hx : x ∉ Subgroup.normalizer (P : Set Q)) :
    Nat.card (Subgroup.normalizer (P : Set Q) ⊓
      (Subgroup.normalizer (P : Set Q)).comap (MulAut.conj x).toMonoidHom : Subgroup Q) = 1 ∨
    Nat.card (Subgroup.normalizer (P : Set Q) ⊓
      (Subgroup.normalizer (P : Set Q)).comap (MulAut.conj x).toMonoidHom : Subgroup Q) = 3 := by
  let H := Subgroup.normalizer (P : Set Q)
  let f := (MulAut.conj x).toMonoidHom
  let K := H ⊓ H.comap f
  have hcardH : Nat.card H = 3 * 7 := hH
  have hK : Nat.card K ∣ 3 * 7 := hcardH ▸ Subgroup.card_dvd_of_le
    (show K ≤ H from inf_le_left)
  have hprime (z : Q) (hz : orderOf z = 7) (hzH : z ∈ H) :
      Subgroup.zpowers z = P.toSubgroup := by
    have hcard : Nat.card (Subgroup.zpowers z) = 7 := (Nat.card_zpowers z).trans hz
    have hp : IsPGroup 7 (Subgroup.zpowers z) :=
      IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hcard)
    have hle : Subgroup.zpowers z ≤ H := Subgroup.zpowers_le.mpr hzH
    have h := hp.inf_normalizer_sylow P
    rw [inf_eq_left.mpr hle, eq_comm, inf_eq_left] at h
    exact Subgroup.eq_of_le_of_card_ge h (hcard.trans hP.symm).ge
  have hnot : ¬ 7 ∣ Nat.card K := by
    intro hd
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := K) 7 hd
    have hzo : orderOf (z : Q) = 7 := (Subgroup.orderOf_coe z).trans hz
    have hfo : orderOf (f z) = 7 := ((MulAut.conj x).orderOf_eq (z : Q)).trans hzo
    have hzP := hprime (z : Q) hzo z.property.1
    have hfP := hprime (f z) hfo z.property.2
    apply hx
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change P.toSubgroup.map f = P.toSubgroup
    calc
      _ = (Subgroup.zpowers (z : Q)).map f := congrArg (fun L : Subgroup Q => L.map f) hzP.symm
      _ = Subgroup.zpowers (f z) := MonoidHom.map_zpowers f _
      _ = _ := hfP
  have hcop := (Nat.prime_seven.coprime_iff_not_dvd.mpr hnot).symm
  exact (Nat.dvd_prime Nat.prime_three).mp (hcop.dvd_of_dvd_mul_right hK)

/-- For a binary extension, a homomorphic lift of the order-twenty-one
Sylow seven normalizer admits a normalized section equivariant on both sides. -/
theorem exists_biequivariantSection_normalizer_seven
    {N E Q : Type*} [Group N] [Finite N] [Group E] [Finite E] [Group Q] [Finite Q]
    {r : ℕ} (S : GroupExtension N E Q) (hN : Nat.card N = 2 ^ r)
    (P : Sylow 7 Q) (hP : Nat.card P = 7)
    (hH : Nat.card (Subgroup.normalizer (P : Set Q)) = 21)
    (α : Subgroup.normalizer (P : Set Q) →* E)
    (hα : ∀ h, S.rightHom (α h) = h.val) :
    ∃ s : S.Section, s 1 = 1 ∧
      (∀ (h : Subgroup.normalizer (P : Set Q)) (x : Q), s (h.val * x) = α h * s x) ∧
      (∀ (h : Subgroup.normalizer (P : Set Q)) (x : Q), s (x * h.val) = s x * α h) := by
  let H := Subgroup.normalizer (P : Set Q)
  apply S.exists_biequivariantSection_of_intertwining_lifts H α hα
  intro x
  by_cases hx : x ∈ H
  · let z : H := ⟨x, hx⟩
    refine ⟨α z, hα z, ?_⟩
    intro h k hk
    have hEq : h * z = z * k := Subtype.ext hk
    simpa only [map_mul] using congrArg α hEq
  · obtain ⟨e, he⟩ := S.rightHom_surjective x
    let f := (MulAut.conj x).toMonoidHom
    let K := H ⊓ H.comap f
    let right : K →* H := Subgroup.inclusion inf_le_left
    let left : K →* H := (f.comp K.subtype).codRestrict H fun k => k.property.2
    let a : K →* E := (MulAut.conj e).toMonoidHom.comp (α.comp right)
    let b : K →* E := α.comp left
    have ha (k : K) : S.rightHom (a k) = (left k).val := by
      change S.rightHom (e * α (right k) * e⁻¹) = (left k).val
      rw [map_mul, map_mul, map_inv, he, hα]
      rfl
    have hb (k : K) : S.rightHom (b k) = (left k).val := hα (left k)
    have hproj : S.rightHom.comp a = S.rightHom.comp b :=
      MonoidHom.ext fun k => (ha k).trans (hb k).symm
    have hinj : Function.Injective (S.rightHom.comp a) := by
      intro j k hjk
      change S.rightHom (a j) = S.rightHom (a k) at hjk
      rw [ha, ha] at hjk
      apply Subtype.ext
      exact (MulAut.conj x).injective hjk
    have hker : ¬ 3 ∣ Nat.card S.rightHom.ker := by
      let eqKer : N ≃* S.rightHom.ker := (MonoidHom.ofInjective S.inl_injective).trans
        (MulEquiv.subgroupCongr S.range_inl_eq_ker_rightHom)
      rw [← Nat.card_congr eqKer.toEquiv, hN]
      exact fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
    have hK : Nat.card K = 1 ∨ Nat.card K = 3 :=
      card_intersection_conjugate_normalizer_seven_eq_one_or_three P hP hH x hx
    have hintertwine : ∃ n ∈ S.rightHom.ker, ∀ k, n * a k = b k * n := by
      rcases hK with hK | hK
      · let : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hK).1
        refine ⟨1, Subgroup.one_mem _, ?_⟩
        intro k
        rw [show k = 1 from Subsingleton.elim _ _, map_one, map_one]
      · exact exists_intertwiner_mem_ker_of_prime_card S.rightHom a b hK hker hproj hinj
    obtain ⟨n, hn, hna⟩ := hintertwine
    refine ⟨n * e, by rw [map_mul, MonoidHom.mem_ker.mp hn, he, one_mul], ?_⟩
    intro h k hk
    have hconj : f k.val = h.val := by
      change x * k.val * x⁻¹ = h.val
      rw [← hk]
      group
    let z : K := ⟨k.val, k.property, by
      change f k.val ∈ H
      rw [hconj]
      exact h.property⟩
    have hleft : left z = h := Subtype.ext hconj
    have hright : right z = k := rfl
    have hstep := hna z
    change n * (e * α (right z) * e⁻¹) = α (left z) * n at hstep
    rw [hleft, hright] at hstep
    calc
      _ = (α h * n) * e := by group
      _ = _ := by rw [← hstep]; group

end Erdos1160

/-- info: 'Erdos1160.exists_biequivariantSection_normalizer_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_biequivariantSection_normalizer_seven

module

public import Erdos1160.PrimeSylowNormalizerIncidence
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section

open Subgroup

namespace Erdos1160

set_option maxHeartbeats 800000

/-- If an abelian prime-product centralizer contains an element of order q,
a proper conjugacy class of that element has at least pq members. -/
theorem prime_product_le_centralizer_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hcop : p.Coprime q)
    (P : Sylow p G) (hP : Nat.card P = p) (hC : Nat.card (centralizer (P : Set G)) = p * q)
    (z : centralizer (P : Set G)) (hz : orderOf z = q) (hH : centralizer ({(z : G)} : Set G) ≠ ⊤) :
    p * q ≤ (centralizer ({(z : G)} : Set G)).index := by
  let C := centralizer (P : Set G)
  let H := centralizer ({(z : G)} : Set G)
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hPC : P.toSubgroup ≤ C := P.le_centralizer
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hP])
  let w : C := ⟨(x : G),hPC x.property⟩
  have hw : orderOf w = p := (Subgroup.orderOf_coe w).symm.trans ((Subgroup.orderOf_coe x).trans hx)
  have hcomm : Commute w z := Subtype.ext (mem_centralizer_iff.mp z.property x x.property)
  let : IsCyclic C := isCyclic_of_orderOf_eq_card (w * z) (by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by simpa [hw,hz] using hcop),hw,hz,hC])
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
  by_contra! hlt
  have hmem : (z : G) ∈ H.normalCore := by
    intro g
    let e := MulAut.conj g
    let E := H.map e.toMonoidHom
    let D := E.subgroupOf C
    let v := e (z : G)
    have he (a : G) (ha : a ∈ E) : a * v = v * a := by
      obtain ⟨s,hs,rfl⟩ := ha
      exact ((map_mul e _ _).symm.trans (congrArg e (mem_centralizer_singleton_iff.mp hs))).trans (map_mul e _ _)
    have hidx : E.index = H.index := H.index_map_equiv e
    have hlt' : D.index < p * q := by
      have hh := relIndex_le_of_le_right (H := E) (K := C) (L := ⊤) le_top (by
        rw [relIndex_top_right]; exact E.index_ne_zero_of_finite)
      rw [relIndex_top_right,hidx] at hh
      exact hh.trans_lt hlt
    have hd := D.index_dvd_card
    rw [hC] at hd
    have mem_of_coprime (a : C) (hc : (orderOf a).Coprime D.index) : a ∈ D := by
      let f := QuotientGroup.mk' D
      have h₁ := orderOf_map_dvd f a
      have h₂ := orderOf_dvd_natCard (f a)
      change orderOf (f a) ∣ D.index at h₂
      exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc h₁ h₂))
    apply mem_centralizer_singleton_iff.mpr
    change v * (z : G) = (z : G) * v
    by_cases hq : q.Coprime D.index
    · exact (he z (mem_of_coprime z (hz ▸ hq))).symm
    · have hp : p.Coprime D.index := by
        by_contra hn
        have hpd := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).not.mp hn
        have hqd := (Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).not.mp hq
        exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero D.index_ne_zero_of_finite) hlt')
          (hcop.mul_dvd_of_dvd_of_dvd (not_not.mp hpd) (not_not.mp hqd))
      have hzP : zpowers (x : G) = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr x.property)
        (by rw [Nat.card_zpowers,Subgroup.orderOf_coe,hx,hP])
      have hv : v ∈ C := by
        apply mem_centralizer_iff.mpr
        intro a ha
        have ha' : a ∈ zpowers (x : G) := by rwa [hzP]
        obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp ha'
        exact (show Commute (x : G) v from he w (mem_of_coprime w (hw ▸ hp))).zpow_left k
      exact congrArg Subtype.val (isMulCommutative_iff.mp (inferInstance : IsMulCommutative C) ⟨v,hv⟩ z)
  have h1 : z = 1 := Subtype.ext (mem_bot.mp (hcore ▸ hmem))
  exact (Fact.out : q.Prime).ne_one (hz.symm.trans (h1 ▸ orderOf_one))

end Erdos1160

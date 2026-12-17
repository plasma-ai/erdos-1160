module

public import Erdos1160.OrderOneHundredEightSylow
public import Erdos1160.OrderNineAlternatingAction
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SchurZassenhaus

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Equiv

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private theorem lifts_klein_centralize_kernel {G : Type*} [Group G] [Finite G]
    (f : G →* alternatingGroup (Fin 4)) (hf : Function.Surjective f)
    (hK : Nat.card f.ker = 9) :
    ∀ k ∈ f.ker, ∀ g : G, f g ∈ alternatingGroup.kleinFour (Fin 4) → g * k * g⁻¹ = k := by
  let K := f.ker
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq
    (p := 3) (show Nat.card K = 3 ^ 2 from hK)
  have hker : K ≤ (MulAut.conjNormal (H := K)).ker := by
    intro k hk
    apply MonoidHom.mem_ker.mpr
    rw [MulAut.conjNormal_val (h := (⟨k, hk⟩ : K))]
    apply MulEquiv.ext
    intro x
    exact (show Commute (⟨k, hk⟩ : K) x from hcomm.is_comm.comm _ _).mul_inv_cancel
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  let u := QuotientGroup.lift K (MulAut.conjNormal (H := K)) hker
  let v := u.comp e.symm.toMonoidHom
  have hkill := kleinFour_le_ker_order_nine_action hK v
  intro k hk g hg
  have hgv : v (f g) = 1 := MonoidHom.mem_ker.mp (hkill hg)
  have he : e (QuotientGroup.mk' K g) = f g := rfl
  rw [← he] at hgv
  change u (e.symm (e (QuotientGroup.mk' K g))) = 1 at hgv
  rw [e.symm_apply_apply] at hgv
  have hg' : MulAut.conjNormal (H := K) g = 1 := hgv
  exact congrArg (fun z : K => (z : G)) (DFunLike.congr_fun hg' (⟨k, hk⟩ : K))

/-- A group of order 108 with a nonnormal Sylow three subgroup has a normal Klein four subgroup. -/
theorem order_one_hundred_eight_normal_klein_of_nonnormal_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 108) (hN : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4 ∧ Nonempty (N ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  have hP : Nat.card P = 27 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 4) hG (by decide)).1
  obtain ⟨_, f, hf, hK, _⟩ := order_one_hundred_eight_of_nonnormal_three hG P
    (fun h => hN ⟨P, h, hP⟩)
  let K := f.ker
  have hfker : f.ker = K := rfl
  have hcentral := lifts_klein_centralize_kernel f hf hK
  let L := alternatingGroup.kleinFour (Fin 4)
  let H := L.comap f
  let : H.Normal := (alternatingGroup.normal_kleinFour (by simp)).comap f
  have hLH : K ≤ H := by
    intro x hx
    change f x ∈ L
    rw [← hfker] at hx
    rw [MonoidHom.mem_ker.mp hx]
    exact L.one_mem
  have hL : Nat.card L = 4 := alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  have hLi := L.card_mul_index
  rw [hL, alternatingGroup.card_of_card_eq_four (by simp)] at hLi
  have hHi : H.index = L.index := L.index_comap_of_surjective hf
  have hH := H.card_mul_index
  rw [hHi, show L.index = 3 by omega, hG] at hH
  have hHcard : Nat.card H = 36 := by omega
  let Q : Sylow 2 H := Classical.choice inferInstance
  have hQ : Nat.card Q = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 9) hHcard (by decide)).1
  let K' := K.subgroupOf H
  let : K'.Normal := (inferInstance : K.Normal).subgroupOf H
  have hK' : Nat.card K' = 9 := (Nat.card_congr
    (Subgroup.subgroupOfEquivOfLe hLH).toEquiv).trans hK
  have hcomp : K'.IsComplement' (Q : Subgroup H) :=
    Subgroup.isComplement'_of_coprime (by rw [hK', hQ, hHcard]) (by rw [hK', hQ]; decide)
  have hKn : K' ≤ Subgroup.normalizer ((Q : Subgroup H) : Set H) := by
    refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    intro k hk
    apply Subgroup.mem_centralizer_iff.mpr
    intro q _
    apply Subtype.ext
    exact (eq_mul_inv_iff_mul_eq.mp (hcentral (k : G) hk (q : G) q.property).symm).symm
  have hQnorm : (Q : Subgroup H).Normal := Subgroup.normalizer_eq_top_iff.mp
    (top_unique (hcomp.sup_eq_top ▸ sup_le hKn (Subgroup.le_normalizer (H := (Q : Subgroup H)))))
  have hQchar := Sylow.characteristic_of_normal Q hQnorm
  let N := (Q : Subgroup H).map H.subtype
  have hNnormal : N.Normal := by
    constructor
    intro n hn g
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hn
    refine Subgroup.mem_map.mpr ⟨MulAut.conjNormal g x, ?_, MulAut.conjNormal_apply g x⟩
    exact Subgroup.characteristic_iff_le_comap.mp hQchar (MulAut.conjNormal g) hx
  have hNcard : Nat.card N = 4 := (Subgroup.card_map_of_injective H.subtype_injective).trans hQ
  let fH := (f.comp H.subtype).codRestrict L fun x => x.property
  have hfH : Function.Surjective fH := by
    intro y
    obtain ⟨x, hx⟩ := hf (y : alternatingGroup (Fin 4))
    have hxL : f x ∈ L := by rw [hx]; exact y.property
    exact ⟨⟨x, hxL⟩, Subtype.ext hx⟩
  have hfHker : fH.ker = K' := by
    ext x
    change fH x = 1 ↔ (x : G) ∈ K
    rw [← hfker, MonoidHom.mem_ker]
    exact Subtype.ext_iff
  let eQ := hcomp.symm.QuotientMulEquiv.symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hfHker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective fH hfH))
  let : IsKleinFour L := alternatingGroup.kleinFour_isKleinFour (by simp)
  obtain ⟨eL⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := L) (G₂ := Klein)
  exact ⟨N, hNnormal, hNcard, ⟨(Subgroup.equivMapOfInjective (Q : Subgroup H)
    H.subtype H.subtype_injective).symm.trans (eQ.trans eL)⟩⟩


/-- info: 'Erdos1160.order_one_hundred_eight_normal_klein_of_nonnormal_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_one_hundred_eight_normal_klein_of_nonnormal_three

end Erdos1160

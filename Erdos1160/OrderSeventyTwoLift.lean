module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.GroupTheory.Sylow
import Erdos1160.SylowCore
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Normal two-subgroups in the Sylow three action at order seventy-two

The preimage of the Klein four subgroup contains a central group of order
three. Its Sylow two subgroup is characteristic in the preimage.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Equiv

private abbrev A4 := alternatingGroup (Fin 4)
private abbrev S4 := Perm (Fin 4)
private abbrev L4 := alternatingGroup.kleinFour (Fin 4)

private theorem alternating_hom_eq_one_of_card_two {D : Type*} [Group D] [Finite D]
    (hD : Nat.card D = 2) (f : A4 →* D) : f = 1 := by
  have hle : (⊤ : Subgroup A4) ≤ f.ker := by
    rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
    intro x hx
    change (x : S4).IsThreeCycle at hx
    have hxorder : orderOf x = 3 := (Subgroup.orderOf_coe x).symm.trans hx.orderOf
    have hd₃ : orderOf (f x) ∣ 3 := hxorder ▸ orderOf_map_dvd f x
    have hd₂ : orderOf (f x) ∣ 2 := hD ▸ orderOf_dvd_natCard (f x)
    have hd := Nat.dvd_gcd hd₃ hd₂
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))
  exact MonoidHom.ext fun x => MonoidHom.mem_ker.mp (hle (Subgroup.mem_top x))

private theorem cyclic_ker_le_conjNormal_ker {G D : Type*} [Group G] [Group D]
    (f : G →* D) [IsCyclic f.ker] : f.ker ≤ (MulAut.conjNormal (H := f.ker)).ker := by
  intro x hx
  apply MonoidHom.mem_ker.mpr
  rw [MulAut.conjNormal_val (h := (⟨x, hx⟩ : f.ker))]
  apply MulEquiv.ext
  intro y
  exact (show Commute (⟨x, hx⟩ : f.ker) y from
    (IsCyclic.isMulCommutative (α := f.ker)).is_comm.comm _ _).mul_inv_cancel

private noncomputable def kernel_conjugation_quotient {G D : Type*} [Group G] [Group D]
    (f : G →* D) (hf : Function.Surjective f) [IsCyclic f.ker] : D →* MulAut f.ker :=
  (QuotientGroup.lift f.ker (MulAut.conjNormal (H := f.ker)) (cyclic_ker_le_conjNormal_ker f)).comp
    (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.toMonoidHom

private theorem kernel_conjugation_eq {G D : Type*} [Group G] [Group D]
    (f : G →* D) (hf : Function.Surjective f) [IsCyclic f.ker] (x : G) :
    kernel_conjugation_quotient f hf (f x) = MulAut.conjNormal (H := f.ker) x := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  change QuotientGroup.lift f.ker (MulAut.conjNormal (H := f.ker))
    (cyclic_ker_le_conjNormal_ker f) (e.symm (f x)) = _
  have hx : f x = e (QuotientGroup.mk' f.ker x) := rfl
  rw [hx, e.symm_apply_apply]
  rfl

private theorem normal_two_subgroup_of_central_three {G : Type*} [Group G] [Finite G]
    (H C : Subgroup G) [H.Normal] (hCH : C ≤ H) (hC : Nat.card C = 3) {a : ℕ}
    (hH : Nat.card H = 2 ^ a * 3) (hcent : ∀ c ∈ C, ∀ g ∈ H, g * c * g⁻¹ = c) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 2 ^ a ∧ R ≤ H := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q : Sylow 2 H := Classical.choice inferInstance
  have hQ := (sylow_card_index_of_card_eq_prime_pow_mul Q hH (by decide)).1
  let C' := C.subgroupOf H
  have hC' : Nat.card C' = 3 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCH).toEquiv).trans hC
  have hcomp : C'.IsComplement' (Q : Subgroup H) :=
    Subgroup.isComplement'_of_coprime (by rw [hC', hQ, hH, Nat.mul_comm])
      (by rw [hC', hQ]; exact (by decide : Nat.Coprime 3 2).pow_right a)
  have hCn : C' ≤ Subgroup.normalizer ((Q : Subgroup H) : Set H) := by
    refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    intro c hc
    apply Subgroup.mem_centralizer_iff.mpr
    intro q _
    apply Subtype.ext
    exact (eq_mul_inv_iff_mul_eq.mp (hcent (c : G) hc (q : G) q.property).symm).symm
  have hQnorm : (Q : Subgroup H).Normal := Subgroup.normalizer_eq_top_iff.mp
    (top_unique (hcomp.sup_eq_top ▸ sup_le hCn (Subgroup.le_normalizer (H := (Q : Subgroup H)))))
  let : (Q : Subgroup H).Characteristic := Sylow.characteristic_of_normal Q hQnorm
  exact ⟨(Q : Subgroup H).map H.subtype, inferInstance,
    (Subgroup.card_map_of_injective H.subtype_injective).trans hQ,
    Subgroup.map_subtype_le (Q : Subgroup H)⟩

/-- A cyclic kernel of order six over A4 gives a normal Sylow two subgroup. -/
theorem order_seventy_two_normal_eight_of_cyclic_six_quotient {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 72) (f : G →* alternatingGroup (Fin 4)) (hf : Function.Surjective f)
    (hK : Nat.card f.ker = 6) [IsCyclic f.ker] :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 8 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut f.ker) := Finite.of_injective
    (fun a : MulAut f.ker => (a : f.ker → f.ker)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut f.ker) = 2 := by rw [IsCyclic.card_mulAut, hK]; decide
  have hconj := alternating_hom_eq_one_of_card_two hAut (kernel_conjugation_quotient f hf)
  have hc (k : G) (hk : k ∈ f.ker) (g : G) : g * k * g⁻¹ = k := by
    have hg := DFunLike.congr_fun hconj (f g)
    rw [kernel_conjugation_eq] at hg
    exact congrArg (fun z : f.ker => (z : G)) (DFunLike.congr_fun hg (⟨k, hk⟩ : f.ker))
  let P : Sylow 3 f.ker := Classical.choice inferInstance
  have hP : Nat.card P = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2) hK (by decide)).1
  let C := (P : Subgroup f.ker).map f.ker.subtype
  have hC : Nat.card C = 3 := (Subgroup.card_map_of_injective f.ker.subtype_injective).trans hP
  have hCK : C ≤ f.ker := Subgroup.map_subtype_le (P : Subgroup f.ker)
  let H := L4.comap f
  let : L4.Normal := alternatingGroup.normal_kleinFour (by simp)
  have hKH : f.ker ≤ H := by
    intro x hx
    change f x ∈ L4
    rw [MonoidHom.mem_ker.mp hx]
    exact L4.one_mem
  have hL : Nat.card L4 = 4 := alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  have hLi := L4.card_mul_index
  rw [hL, alternatingGroup.card_of_card_eq_four (by simp)] at hLi
  have hHi : H.index = L4.index := L4.index_comap_of_surjective hf
  have hH := H.card_mul_index
  rw [hHi, show L4.index = 3 by omega, hG] at hH
  obtain ⟨R, hn, hr, _⟩ := normal_two_subgroup_of_central_three H C (hCK.trans hKH) hC
    (a := 3) (by omega) (fun c hC' g _ => hc c (hCK hC') g)
  exact ⟨R, hn, hr⟩

/-- A kernel of order three over S4 lifts its normal Klein four subgroup
through a normal group of order four. -/
theorem order_seventy_two_normal_four_of_symmetric_quotient {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 72) (f : G →* Perm (Fin 4)) (hf : Function.Surjective f)
    (hK : Nat.card f.ker = 3) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 4 ∧
      R ≤ (((alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype).comap f) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsCyclic f.ker := isCyclic_of_prime_card hK
  let : Finite (MulAut f.ker) := Finite.of_injective
    (fun a : MulAut f.ker => (a : f.ker → f.ker)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut f.ker) = 2 := by rw [IsCyclic.card_mulAut, hK]; decide
  let L := L4.map A4.subtype
  let : L4.Characteristic := alternatingGroup.characteristic_kleinFour (by simp)
  let H := L.comap f
  have hconj := alternating_hom_eq_one_of_card_two hAut
    ((kernel_conjugation_quotient f hf).comp A4.subtype)
  have hcent (k : G) (hk : k ∈ f.ker) (g : G) (hg : g ∈ H) : g * k * g⁻¹ = k := by
    obtain ⟨y, _, hy⟩ := Subgroup.mem_map.mp hg
    have h := DFunLike.congr_fun hconj y
    change kernel_conjugation_quotient f hf (A4.subtype y) = 1 at h
    rw [hy, kernel_conjugation_eq] at h
    exact congrArg (fun z : f.ker => (z : G)) (DFunLike.congr_fun h (⟨k, hk⟩ : f.ker))
  have hKH : f.ker ≤ H := by
    intro x hx
    change f x ∈ L
    rw [MonoidHom.mem_ker.mp hx]
    exact L.one_mem
  have hL : Nat.card L = 4 := (Subgroup.card_map_of_injective A4.subtype_injective).trans
    (alternatingGroup.kleinFour_card_of_card_eq_four (by simp))
  have hLi := L.card_mul_index
  have hS : Nat.card S4 = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  rw [hL, hS] at hLi
  have hHi : H.index = L.index := L.index_comap_of_surjective hf
  have hH := H.card_mul_index
  rw [hHi, show L.index = 6 by omega, hG] at hH
  exact normal_two_subgroup_of_central_three H f.ker hKH hK (a := 2) (by omega) hcent

/-- info: 'Erdos1160.order_seventy_two_normal_eight_of_cyclic_six_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_seventy_two_normal_eight_of_cyclic_six_quotient

/-- info: 'Erdos1160.order_seventy_two_normal_four_of_symmetric_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_seventy_two_normal_four_of_symmetric_quotient

end Erdos1160

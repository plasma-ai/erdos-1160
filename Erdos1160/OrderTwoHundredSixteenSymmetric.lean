module

public import Erdos1160.SymmetricFourKleinComplement
public import Mathlib.GroupTheory.SemidirectProduct
import Erdos1160.OrderNineAlternatingAction
import Erdos1160.SylowCore
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# The symmetric quotient at order 216

The Klein four subgroup acts trivially on the kernel of order nine. Its
preimage therefore has a characteristic Sylow two subgroup. The preimage
of a point stabilizer complements this lifted Klein four subgroup.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Equiv

private abbrev S4 := Perm (Fin 4)
private abbrev A4 := alternatingGroup (Fin 4)
private abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

private theorem symmetric_klein_centralizes_order_nine_kernel {G : Type*} [Group G] [Finite G]
    (f : G →* S4) (hf : Function.Surjective f) (hK : Nat.card f.ker = 9) :
    ∀ k ∈ f.ker, ∀ g : G, f g ∈ symmetricFourKlein → g * k * g⁻¹ = k := by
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
  have hkill := kleinFour_le_ker_order_nine_action hK (v.comp A4.subtype)
  intro k hk g hg
  obtain ⟨a, ha, hag⟩ := Subgroup.mem_map.mp hg
  have hgv : v (f g) = 1 := by
    rw [← hag]
    exact MonoidHom.mem_ker.mp (hkill ha)
  have he : e (QuotientGroup.mk' K g) = f g := rfl
  rw [← he] at hgv
  change u (e.symm (e (QuotientGroup.mk' K g))) = 1 at hgv
  rw [e.symm_apply_apply] at hgv
  have hg' : MulAut.conjNormal (H := K) g = 1 := hgv
  exact congrArg (fun z : K => (z : G)) (DFunLike.congr_fun hg' (⟨k, hk⟩ : K))

private theorem normal_four_lift {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 216) (f : G →* S4) (hf : Function.Surjective f)
    (hK : Nat.card f.ker = 9) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 4 ∧ R ≤ symmetricFourKlein.comap f := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := symmetricFourKlein
  let : L.Normal := symmetric_four_klein_normal
  let H := L.comap f
  let K := f.ker
  let : H.Normal := inferInstance
  have hKH : K ≤ H := by
    intro x hx
    change f x ∈ L
    rw [MonoidHom.mem_ker.mp hx]
    exact L.one_mem
  have hL : Nat.card L = 4 := symmetric_four_klein_card
  have hS : Nat.card S4 = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hLi := L.card_mul_index
  rw [hL, hS] at hLi
  have hHi : H.index = L.index := L.index_comap_of_surjective hf
  have hH := H.card_mul_index
  rw [hHi, show L.index = 6 by omega, hG] at hH
  have hHcard : Nat.card H = 36 := by omega
  let Q : Sylow 2 H := Classical.choice inferInstance
  have hQ : Nat.card Q = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 9) hHcard (by decide)).1
  let K' := K.subgroupOf H
  have hK' : Nat.card K' = 9 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv).trans hK
  have hcomp : K'.IsComplement' (Q : Subgroup H) :=
    Subgroup.isComplement'_of_coprime (by rw [hK', hQ, hHcard]) (by rw [hK', hQ]; decide)
  have hcentral := symmetric_klein_centralizes_order_nine_kernel f hf hK
  have hKn : K' ≤ Subgroup.normalizer ((Q : Subgroup H) : Set H) := by
    refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    intro k hk
    apply Subgroup.mem_centralizer_iff.mpr
    intro q _
    apply Subtype.ext
    exact (eq_mul_inv_iff_mul_eq.mp (hcentral (k : G) hk (q : G) q.property).symm).symm
  have hQnorm : (Q : Subgroup H).Normal := Subgroup.normalizer_eq_top_iff.mp
    (top_unique (hcomp.sup_eq_top ▸ sup_le hKn (Subgroup.le_normalizer (H := (Q : Subgroup H)))))
  let : (Q : Subgroup H).Characteristic := Sylow.characteristic_of_normal Q hQnorm
  exact ⟨(Q : Subgroup H).map H.subtype, inferInstance,
    (Subgroup.card_map_of_injective H.subtype_injective).trans hQ,
    Subgroup.map_subtype_le (Q : Subgroup H)⟩

/-- A symmetric quotient with kernel of order nine splits the group over
its lifted normal Klein four subgroup. -/
theorem order_two_hundred_sixteen_split_over_four_of_symmetric_quotient
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 216)
    (f : G →* Equiv.Perm (Fin 4)) (hf : Function.Surjective f) (hK : Nat.card f.ker = 9) :
    ∃ Q : Subgroup G, Nat.card Q = 54 ∧
      ∃ φ : Q →* MulAut (Multiplicative (ZMod 2 × ZMod 2)),
        Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2) ⋊[φ] Q) := by
  obtain ⟨R, hRn, hR, hRL⟩ := normal_four_lift hG f hf hK
  let : R.Normal := hRn
  let L := symmetricFourKlein
  let T := MulAction.stabilizer (Perm (Fin 4)) (0 : Fin 4)
  let Q := T.comap f
  have hRK : Disjoint R f.ker := Subgroup.disjoint_of_coprime_natCard (by rw [hR, hK]; decide)
  have hLT : Disjoint L T := symmetric_four_klein_isComplement'_point_stabilizer.disjoint
  have hRQ : Disjoint R Q := by
    apply Subgroup.disjoint_def.mpr
    intro x hx hQ
    exact Subgroup.disjoint_def.mp hRK hx (MonoidHom.mem_ker.mpr
      (Subgroup.disjoint_def.mp hLT (hRL hx) hQ))
  have hS : Nat.card S4 = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hT := T.card_mul_index
  rw [show Nat.card T = 6 from symmetric_four_point_stabilizer_card, hS] at hT
  have hQi : Q.index = T.index := T.index_comap_of_surjective hf
  have hQ := Q.card_mul_index
  rw [hQi, show T.index = 4 by omega, hG] at hQ
  have hQc : Nat.card Q = 54 := by omega
  have hcomp : R.IsComplement' Q := Subgroup.isComplement'_of_card_mul_and_disjoint
    (by rw [hR, hQc, hG]) hRQ
  let fR : R →* L := (f.comp R.subtype).codRestrict L (fun x => hRL x.property)
  have hfR : Function.Injective fR := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    refine le_antisymm ?_ bot_le
    intro x hx
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    exact Subgroup.disjoint_def.mp hRK x.property (MonoidHom.mem_ker.mpr
      (congrArg Subtype.val (MonoidHom.mem_ker.mp hx)))
  have hL : Nat.card L = 4 := symmetric_four_klein_card
  let e := (Finite.equivFin R).trans ((finCongr (hR.trans hL.symm)).trans (Finite.equivFin L).symm)
  let eR := MulEquiv.ofBijective fR ⟨hfR, hfR.surjective_of_finite e⟩
  let L' := alternatingGroup.kleinFour (Fin 4)
  let eL := (Subgroup.equivMapOfInjective L' A4.subtype A4.subtype_injective).symm
  let : IsKleinFour L' := alternatingGroup.kleinFour_isKleinFour (by simp)
  obtain ⟨eK⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := L') (G₂ := V4)
  let eR' := eR.trans (eL.trans eK)
  exact ⟨Q, hQc, _, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
    (SemidirectProduct.congr' eR' (MulEquiv.refl Q))⟩⟩

/-- info: 'Erdos1160.order_two_hundred_sixteen_split_over_four_of_symmetric_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_two_hundred_sixteen_split_over_four_of_symmetric_quotient

end Erdos1160

module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.SemidirectProduct
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.KleinOddActions
import Erdos1160.SylowCore
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Groups of order thirty-six with nonnormal Sylow three

The Sylow three coset action has an alternating image and a central kernel
of order three. The preimage of the normal Klein four subgroup has a unique
Sylow two subgroup, which is therefore normal in the ambient group.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Equiv

namespace Erdos1160

private abbrev Nine := Multiplicative (ZMod 9)
private abbrev Plane := Multiplicative (ZMod 3 × ZMod 3)
private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private theorem alternating_hom_eq_one {D : Type*} [Group D] [Finite D]
    (hD : Nat.card D = 2) (f : alternatingGroup (Fin 4) →* D) :
    f = 1 := by
  have hle : (⊤ : Subgroup (alternatingGroup (Fin 4))) ≤ f.ker := by
    rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
    intro x hx
    change (x : Perm (Fin 4)).IsThreeCycle at hx
    have hxorder : orderOf x = 3 := (Subgroup.orderOf_coe x).symm.trans hx.orderOf
    have hd₃ : orderOf (f x) ∣ 3 := hxorder ▸ orderOf_map_dvd f x
    have hd₂ : orderOf (f x) ∣ 2 := hD ▸ orderOf_dvd_natCard (f x)
    have hd := Nat.dvd_gcd hd₃ hd₂
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))
  exact MonoidHom.ext fun x => MonoidHom.mem_ker.mp (hle (Subgroup.mem_top x))

private theorem central_of_card_three_quotient_alternating {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 3)
    (e : G ⧸ K ≃* alternatingGroup (Fin 4)) :
    ∀ k ∈ K, ∀ g : G, g * k * g⁻¹ = k := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsCyclic K := isCyclic_of_prime_card hK
  let : Finite (MulAut K) := Finite.of_injective
    (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
  have hA : Nat.card (MulAut K) = 2 := by rw [IsCyclic.card_mulAut, hK]; decide
  have hker : K ≤ (MulAut.conjNormal (H := K)).ker := by
    intro k hk
    apply MonoidHom.mem_ker.mpr
    rw [MulAut.conjNormal_val (h := (⟨k, hk⟩ : K))]
    apply MulEquiv.ext
    intro x
    exact (show Commute (⟨k, hk⟩ : K) x from
      (IsCyclic.isMulCommutative (α := K)).is_comm.comm _ _).mul_inv_cancel
  let u := QuotientGroup.lift K (MulAut.conjNormal (H := K)) hker
  let v := u.comp e.symm.toMonoidHom
  have hv := alternating_hom_eq_one hA v
  intro k hk g
  have hgv : v (e (QuotientGroup.mk' K g)) = 1 := DFunLike.congr_fun hv _
  have hg : MulAut.conjNormal (H := K) g = 1 := by
    change u (e.symm (e (QuotientGroup.mk' K g))) = 1 at hgv
    rw [e.symm_apply_apply] at hgv
    exact hgv
  exact congrArg (fun z : K => (z : G)) (DFunLike.congr_fun hg (⟨k, hk⟩ : K))

private theorem card_sylow_three_core_of_order_thirty_six {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (P : Sylow 3 G) (hG : Nat.card G = 36)
    (hPN : ¬ (P : Subgroup G).Normal) : Nat.card P.normalCore = 3 := by
  obtain ⟨hP, hPi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 2) (k := 4) hG (by decide)
  have hKdvd : Nat.card P.normalCore ∣ 3 ^ 2 := by
    rw [← hP]
    exact Subgroup.card_dvd_of_le P.normalCore_le
  obtain ⟨j, hj, hjcard⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hKdvd
  have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hjcases with rfl | rfl | rfl
  · have hK : Nat.card P.normalCore = 1 := hjcard
    have hindex := P.normalCore.card_mul_index
    rw [hK, one_mul, hG] at hindex
    have hdiv := card_core_quotient_dvd_factorial (P : Subgroup G)
    rw [← P.normalCore.index_eq_card, hindex, hPi] at hdiv
    exact ((by decide : ¬ 36 ∣ (4 : ℕ).factorial) hdiv).elim
  · exact hjcard
  · have hK : Nat.card P.normalCore = 9 := hjcard
    have hPcard : Nat.card P = 9 := hP
    have heq : P.normalCore = P := Subgroup.eq_of_le_of_card_ge P.normalCore_le
      (hPcard.trans hK.symm).le
    exact (hPN (heq ▸ (inferInstance : P.normalCore.Normal))).elim

private theorem alternating_equiv_of_injective_perm_four {G : Type*} [Group G] [Finite G]
    (f : G →* Perm (Fin 4)) (hf : Function.Injective f) (hG : Nat.card G = 12) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  let e := MonoidHom.ofInjective hf
  have hR : Nat.card f.range = 12 := (Nat.card_congr e.toEquiv).symm.trans hG
  have hS : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hindex := f.range.card_mul_index
  rw [hR, hS] at hindex
  have hAlt : f.range = alternatingGroup (Fin 4) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by omega)
  exact ⟨e.trans (MulEquiv.subgroupCongr hAlt)⟩

private theorem core_quotient_alternating {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hindex : H.index = 4) (hquot : Nat.card (G ⧸ H.normalCore) = 12) :
    Nonempty (G ⧸ H.normalCore ≃* alternatingGroup (Fin 4)) := by
  let e : G ⧸ H ≃ Fin 4 := (Finite.equivFin (G ⧸ H)).trans
    (finCongr (H.index_eq_card.symm.trans hindex))
  let f := e.permCongrHom.toMonoidHom.comp (coreQuotientAction H)
  exact alternating_equiv_of_injective_perm_four f
    (e.permCongrHom.injective.comp (coreQuotientAction_injective H)) hquot

/-- A group of order thirty-six with a nonnormal Sylow three subgroup has a
normal subgroup isomorphic to the Klein four group. -/
theorem order_thirty_six_normal_klein_of_nonnormal_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 36) (hN : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4 ∧
      Nonempty (N ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  obtain ⟨hP, hPi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 2) (k := 4) hG (by decide)
  let K : Subgroup G := P.normalCore
  have hK : Nat.card K = 3 := card_sylow_three_core_of_order_thirty_six P hG
    (fun hn => hN ⟨P, hn, hP⟩)
  have hKi : K.index = 12 := by
    have hcard := K.card_mul_index
    rw [hK, hG] at hcard
    omega
  obtain ⟨e⟩ := core_quotient_alternating (P : Subgroup G) hPi (K.index_eq_card.symm.trans hKi)
  have hcentral := central_of_card_three_quotient_alternating K hK e
  let f := e.toMonoidHom.comp (QuotientGroup.mk' K)
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective K)
  have hfker : f.ker = K := by
    ext x
    rw [MonoidHom.mem_ker]
    change e (QuotientGroup.mk' K x) = 1 ↔ x ∈ K
    rw [← map_one e, e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff x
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
  have hHcard : Nat.card H = 12 := by omega
  let Q : Sylow 2 H := Classical.choice inferInstance
  have hQ : Nat.card Q = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 3) hHcard (by decide)).1
  let K' := K.subgroupOf H
  let : K'.Normal := (inferInstance : K.Normal).subgroupOf H
  have hK' : Nat.card K' = 3 := (Nat.card_congr
    (Subgroup.subgroupOfEquivOfLe hLH).toEquiv).trans hK
  have hcomp : K'.IsComplement' (Q : Subgroup H) :=
    Subgroup.isComplement'_of_coprime (by rw [hK', hQ, hHcard]) (by rw [hK', hQ]; decide)
  have hKn : K' ≤ Subgroup.normalizer ((Q : Subgroup H) : Set H) := by
    refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    intro k hk
    apply Subgroup.mem_centralizer_iff.mpr
    intro q _
    apply Subtype.ext
    exact (eq_mul_inv_iff_mul_eq.mp (hcentral (k : G) hk (q : G)).symm).symm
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

private theorem nonnormal_three_models (G : FiniteGrp.{0}) (hG : Nat.card G = 36)
    (hN : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) :
    (∃ φ : Nine →* MulAut Klein, Nonempty (G ≃* Klein ⋊[φ] Nine)) ∨
    (∃ φ : Plane →* MulAut Klein, Nonempty (G ≃* Klein ⋊[φ] Plane)) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  have hP : Nat.card P = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 4) hG (by decide)).1
  obtain ⟨N, hNnormal, hNcard, ⟨eN⟩⟩ := order_thirty_six_normal_klein_of_nonnormal_three hG hN
  let : N.Normal := hNnormal
  have hcomp : N.IsComplement' (P : Subgroup G) :=
    Subgroup.isComplement'_of_coprime (by rw [hNcard, hP, hG]) (by rw [hNcard, hP]; decide)
  let e := (SemidirectProduct.mulEquivSubgroup hcomp).symm
  rcases order_prime_square_models Nat.prime_three (FiniteGrp.of P) hP with h | h
  · obtain ⟨eP⟩ := h
    exact Or.inl ⟨_, ⟨e.trans (SemidirectProduct.congr' eN eP)⟩⟩
  · obtain ⟨eP⟩ := h
    exact Or.inr ⟨_, ⟨e.trans (SemidirectProduct.congr' eN eP)⟩⟩

/-- At most twelve classes of order thirty-six have a nonnormal Sylow three subgroup. -/
theorem g_thirty_six_nonnormal_three_le_twelve :
    gWith (fun G : FiniteGrp.{0} => ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 36 ≤ 12 := by
  let : Finite (MulAut Klein) := Finite.of_injective
    (fun e : MulAut Klein => (e : Klein → Klein)) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] : Finite (D →* MulAut Klein) := Finite.of_injective
    (fun φ : D →* MulAut Klein => (φ : D → MulAut Klein)) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] (φ : D →* MulAut Klein) : Finite (Klein ⋊[φ] D) :=
    Finite.of_equiv (Klein × D) SemidirectProduct.equivProd.symm
  let M := (Nine →* MulAut Klein) ⊕ (Plane →* MulAut Klein)
  let model : M → FiniteGrp.{0}
    | Sum.inl φ => FiniteGrp.of (Klein ⋊[φ] Nine)
    | Sum.inr φ => FiniteGrp.of (Klein ⋊[φ] Plane)
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 36 ∧
      ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9} ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, hN⟩, rfl⟩
    rcases nonnormal_three_models G hG hN with ⟨φ, h⟩ | ⟨φ, h⟩
    · exact ⟨Sum.inl φ, ((cls_eq_iff G _).mpr h).symm⟩
    · exact ⟨Sum.inr φ, ((cls_eq_iff G _).mpr h).symm⟩
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card M := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 12 := by
      rw [Nat.card_sum]
      exact Nat.add_le_add card_klein_four_actions_of_cyclic_nine_le_three
        card_klein_four_actions_of_elementary_nine_le_nine

/-- info: 'Erdos1160.g_thirty_six_nonnormal_three_le_twelve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_thirty_six_nonnormal_three_le_twelve

end Erdos1160

module

public import Erdos1160.PrimeCofactor
public import Erdos1160.PrimeSquareAutOrder
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderEight
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.SplitActionCount
import Erdos1160.TernaryEightConjugacy

/-!
# Groups of order 360 with a normal Sylow three subgroup

A normal subgroup of order nine has a complement of order forty.
The action is determined on a Sylow two subgroup of the complement.
The ternary plane chart bounds the representations for the elementary kernel.
-/

@[expose] public section

open CategoryTheory SemidirectProduct
open scoped Pointwise

namespace Erdos1160

private theorem order_forty_action_restriction_injective {A : Type} [Group A] [Finite A]
    (hA : ¬ 5 ∣ Nat.card A) (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 40)
    (P : Sylow 2 Q) :
    Function.Injective (fun φ : Q →* A => φ.comp (P : Subgroup Q).subtype) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let R : Sylow 5 Q := default
  have hP : Nat.card P = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 5) hQ (by decide)).1
  have hR : Nat.card R = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 8) hQ (by decide)).1
  let K : Subgroup Q := (P : Subgroup Q) ⊔ (R : Subgroup Q)
  have h8 : 8 ∣ Nat.card K := hP ▸ Subgroup.card_dvd_of_le le_sup_left
  have h5 : 5 ∣ Nat.card K := hR ▸ Subgroup.card_dvd_of_le le_sup_right
  have h40 : 40 ∣ Nat.card K := Nat.lcm_dvd h8 h5
  have hK : K = ⊤ := K.eq_top_of_card_eq (Nat.dvd_antisymm K.card_subgroup_dvd_card (hQ ▸ h40))
  have hgen : Subgroup.closure ((P : Set Q) ∪ (R : Set Q)) = ⊤ := by
    rw [Subgroup.closure_union]
    change Subgroup.closure ((P : Subgroup Q) : Set Q) ⊔
      Subgroup.closure ((R : Subgroup Q) : Set Q) = ⊤
    simpa only [Subgroup.closure_eq] using hK
  have hkill (φ : Q →* A) {x : Q} (hx : x ∈ (R : Subgroup Q)) : φ x = 1 := by
    have h5 : orderOf (φ x) ∣ 5 := (orderOf_map_dvd φ x).trans
      (hR ▸ (R : Subgroup Q).orderOf_dvd_natCard hx)
    have hA' := orderOf_dvd_natCard (φ x)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (Nat.prime_five.coprime_iff_not_dvd.mpr hA) h5 hA')
  intro φ ψ h
  apply MonoidHom.eq_of_eqOn_dense hgen
  intro x hx
  rcases hx with hx | hx
  · exact DFunLike.congr_fun h ⟨x, hx⟩
  · exact (hkill φ hx).trans (hkill ψ hx).symm

private theorem split_order_three_hundred_sixty_cyclic_nine_le
    (N Q : FiniteGrp.{0}) [IsCyclic N] (hN : Nat.card N = 9) (hQ : Nat.card Q = 40) :
    gWith (HasSplitPresentation N Q) 360 ≤ 8 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  let P : Sylow 2 Q := default
  have hP : Nat.card P = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 5) hQ (by decide)).1
  have hAut : Nat.card (MulAut N) = 6 := by
    rw [IsCyclic.card_mulAut, hN]
    decide +kernel
  have hS : Nat.card S = 2 := by
    rw [S.card_eq_multiplicity, hAut]
    decide +kernel
  let : Finite (Q →* S) := Finite.of_injective
    (fun f : Q →* S => (f : Q → S)) DFunLike.coe_injective
  let : Finite (P →* S) := Finite.of_injective
    (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  have hS5 : ¬ 5 ∣ Nat.card S := by rw [hS]; decide
  have hsize : Nat.card (Q →* S) ≤ 8 := calc
    _ ≤ Nat.card (P →* S) := Nat.card_le_card_of_injective _
      (order_forty_action_restriction_injective hS5 Q hQ P)
    _ ≤ Nat.card S ^ Group.rank P := card_monoidHom_le_card_pow_rank
    _ ≤ 8 := by
      rw [hS]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (rank_le_of_card_two_pow P (a := 3) hP)
  apply gWith_split_le_of_representatives N Q 360 8
  refine ⟨Q →* S, inferInstance, S.toSubgroup.subtype.comp, hsize, ?_⟩
  intro φ
  have h2 : Nat.card φ.range ∣ 2 := by
    have hd40 : Nat.card φ.range ∣ 40 := hQ ▸ Subgroup.card_range_dvd φ
    have hd6 : Nat.card φ.range ∣ 6 := hAut ▸ φ.range.card_subgroup_dvd_card
    exact Nat.dvd_gcd hd40 hd6
  have hr : IsPGroup 2 φ.range := IsPGroup.of_card_dvd_pow (n := 1) h2
  obtain ⟨T, hT⟩ := hr.exists_le_sylow
  obtain ⟨e, he⟩ := MulAction.exists_smul_eq (MulAut N) T S
  have hmap := congrArg (fun U : Sylow 2 (MulAut N) => (U : Subgroup (MulAut N))) he
  rw [Sylow.coe_subgroup_smul] at hmap
  let χ := (MulAut.conj e).toMonoidHom.comp φ
  have hχ : χ.range ≤ S := by
    change ((MulAut.conj e).toMonoidHom.comp φ).range ≤ S
    rw [MonoidHom.range_comp]
    change T.toSubgroup.map (MulAut.conj e).toMonoidHom = S.toSubgroup at hmap
    exact hmap ▸ Subgroup.map_mono hT
  let ψ := χ.codRestrict S (fun x => hχ ⟨x, rfl⟩)
  have hψ : S.toSubgroup.subtype.comp ψ = χ := MonoidHom.ext fun _ => rfl
  refine ⟨ψ, ⟨?_⟩⟩
  rw [hψ]
  exact SemidirectProduct.congr' (φ₁ := φ) e (MulEquiv.refl Q)

private abbrev Plane := FiniteGrp.of (Multiplicative TernaryPlane)

private theorem split_order_three_hundred_sixty_plane_le
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 40) :
    gWith (HasSplitPresentation Plane Q) 360 ≤ 76 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 2 Q := default
  have hP : Nat.card P = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 5) hQ (by decide)).1
  obtain ⟨i, ⟨eP⟩⟩ := order_eight_encoded_models P hP
  obtain ⟨I, hFinite, rep, hI, hrep⟩ := exists_conjugacy_chart_ternary_plane_order_eight
  let (j : Fin 5) : Finite (I j) := hFinite j
  let : Finite (MulAut Plane) := Finite.of_injective
    (fun u : MulAut Plane => (u : Plane → Plane)) DFunLike.coe_injective
  let : Finite (Q →* MulAut Plane) := Finite.of_injective
    (fun f : Q →* MulAut Plane => (f : Q → MulAut Plane)) DFunLike.coe_injective
  let : Finite (P →* MulAut Plane) := Finite.of_injective
    (fun f : P →* MulAut Plane => (f : P → MulAut Plane)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut Plane) = 48 := by
    change Nat.card (MulAut (Multiplicative (ZMod 3 × ZMod 3))) = 48
    rw [card_mulAut_elementary_plane]
    decide
  let restrict (φ : Q →* MulAut Plane) := φ.comp (P : Subgroup Q).subtype
  have hrestrict : Function.Injective restrict :=
    order_forty_action_restriction_injective (by rw [hAut]; decide) Q hQ P
  let A := {φ : Q →* MulAut Plane // ∃ r : I i, restrict φ = (rep i r).comp eP.toMonoidHom}
  let code (φ : A) : I i := φ.property.choose
  have hcode : Function.Injective code := by
    intro φ ψ h
    apply Subtype.ext
    apply hrestrict
    rw [φ.property.choose_spec, ψ.property.choose_spec]
    exact congrArg (fun r => (rep i r).comp eP.toMonoidHom) h
  have hinj : Function.Injective (fun r : I i => (⟨i, r⟩ : Σ j, I j)) := by
    intro r s hs
    exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  have hcard : Nat.card A ≤ 76 :=
    (Nat.card_le_card_of_injective code hcode).trans
      ((Nat.card_le_card_of_injective _ hinj).trans hI)
  apply gWith_split_le_of_representatives Plane Q 360 76
  refine ⟨A, inferInstance, Subtype.val, hcard, fun φ => ?_⟩
  obtain ⟨r, u, hu⟩ := hrep i ((restrict φ).comp eP.symm.toMonoidHom)
  let χ := (MulAut.conj u).toMonoidHom.comp φ
  have hχ : restrict χ = (rep i r).comp eP.toMonoidHom := by
    apply MonoidHom.ext
    intro p
    have he := DFunLike.congr_fun hu (eP p)
    change MulAut.conj u (φ (eP.symm (eP p) : Q)) = rep i r (eP p) at he
    rw [eP.symm_apply_apply] at he
    exact he
  exact ⟨⟨χ, r, hχ⟩, ⟨SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl Q)⟩⟩

private theorem split_order_three_hundred_sixty_normal_nine_le
    (N Q : FiniteGrp.{0}) (hN : Nat.card N = 9) (hQ : Nat.card Q = 40) :
    gWith (HasSplitPresentation N Q) 360 ≤ 76 := by
  rcases order_prime_square_models Nat.prime_three N hN with hc | he
  · obtain ⟨eN⟩ := hc
    let : IsCyclic N := eN.isCyclic.mpr inferInstance
    exact (split_order_three_hundred_sixty_cyclic_nine_le N Q hN hQ).trans (by decide)
  · obtain ⟨e⟩ := he
    let eN : N ≃* Plane := e
    have hsub : classesWith (HasSplitPresentation N Q) 360 ⊆
        classesWith (HasSplitPresentation Plane Q) 360 := by
      rintro _ ⟨G, ⟨hG, φ, ⟨u⟩⟩, rfl⟩
      exact ⟨G, ⟨hG, _, ⟨u.trans (SemidirectProduct.congr' eN (MulEquiv.refl Q))⟩⟩, rfl⟩
    exact (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans
      (split_order_three_hundred_sixty_plane_le Q hQ)

/-- At most 6,080 isomorphism classes of groups of order 360 have a normal
subgroup of order nine. -/
theorem gWith_normal_nine_order_three_hundred_sixty_le_6080 :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 360 ≤ 6080 := by
  let A (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  let B (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 9 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 40 ∧ True ∧ HasSplitPresentation N Q G
  have hcover : classesWith A 360 ⊆ classesWith B 360 := by
    rintro _ ⟨G, ⟨hG, N, hnormal, hN⟩, rfl⟩
    let : N.Normal := hnormal
    have hindex : N.index = 40 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hindex]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    exact ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q,
      hQ.symm.index_eq_card.symm.trans hindex, trivial,
      ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩⟩, rfl⟩
  have hB := gWith_split_le_of_kernel_and_complement_bounds 9 40 360 76 (fun _ => True)
    (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => split_order_three_hundred_sixty_normal_nine_le N Q hN hQ)
  have h9 : g 9 = 2 := g_prime_sq Nat.prime_three
  calc
    _ ≤ gWith B 360 := Set.ncard_le_ncard hcover (classesWith_finite B 360)
    _ ≤ g 9 * (g 40 * 76) := hB
    _ ≤ 6080 := by
      have h40 : g 40 ≤ 40 := g_forty_le.trans (Nat.mul_le_mul_left 8 g_eight_le_five)
      rw [h9]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right 76 h40)

/-- The tighter normal-nine count gives the original three-part bound. -/
theorem gWith_normal_nine_order_three_hundred_sixty_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 360 ≤ 327680 :=
  gWith_normal_nine_order_three_hundred_sixty_le_6080.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.gWith_normal_nine_order_three_hundred_sixty_le_6080' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_nine_order_three_hundred_sixty_le_6080

/-- info: 'Erdos1160.gWith_normal_nine_order_three_hundred_sixty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_nine_order_three_hundred_sixty_le

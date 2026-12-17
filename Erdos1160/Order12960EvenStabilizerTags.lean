module

public import Erdos1160.Order12960PlaneOrbits
import all Erdos1160.OrderNineAlternatingAction
import Erdos1160.SylowCore

/-! # Even stabilizers of indices nine and eighteen in the marked action -/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order12960

local notation "A" => alternatingGroup (Fin 4)
local notation "V" => alternatingGroup.kleinFour (Fin 4)

variable {E : Type} [CommGroup E] [Finite E] (ρ : A →* MulAut E)
local notation "B" => E ⋊[ρ] A
local notation "ι" => (SemidirectProduct.inl : E →* B)
local notation "j" => (SemidirectProduct.inr : A →* B)

local instance evenTagFinite : Finite B := Finite.of_equiv (E × A) SemidirectProduct.equivProd.symm

omit [Finite E] in
private theorem conjugate_plane (g : B) (W : Subgroup E) :
    (W.map ι).map (MulAut.conj g).toMonoidHom = (W.map (ρ g.right).toMonoidHom).map ι := by
  rw [map_map, map_map]
  congr 1
  apply MonoidHom.ext
  intro x
  change g * ι x * g⁻¹ = ι (ρ g.right x)
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply SemidirectProduct.ext
  · change g.left * ρ g.right x = ρ g.right x * ρ 1 g.left
    rw [map_one, MulAut.one_apply, mul_comm]
  · simp

omit [Finite E] in
private theorem conjugate_right (a : A) (U : Subgroup A) :
    (U.map j).map (MulAut.conj (j a)).toMonoidHom = (U.map (MulAut.conj a).toMonoidHom).map j := by
  rw [map_map,map_map]
  congr 1
  apply MonoidHom.ext
  intro x
  change j a * j x * (j a)⁻¹ = j (a*x*a⁻¹)
  rw [map_mul,map_mul,map_inv]

private noncomputable def standardTwoSylow (hb : Nat.card B = 324) : Sylow 2 B := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let U := (V).map j
  have hu : Nat.card U = 4 := (card_map_of_injective SemidirectProduct.inr_injective).trans
    (alternatingGroup.kleinFour_card_of_card_eq_four (by simp))
  exact (IsPGroup.of_card (p := 2) (n := 2) hu).toSylow (by rw [index_eq_card_div,hb,hu]; decide)

noncomputable def referenceInvolution : A :=
  Classical.choose (exists_prime_orderOf_dvd_card' (G := A) 2 (by
    rw [alternatingGroup.card_of_card_eq_four (by simp)]; decide))

private theorem reference_order : orderOf referenceInvolution = 2 :=
  Classical.choose_spec (exists_prime_orderOf_dvd_card' (G := A) 2 (by
    rw [alternatingGroup.card_of_card_eq_four (by simp)]; decide))

private theorem normalize_two (hb : Nat.card B = 324) (U : Subgroup B) (hu : Nat.card U = 2) :
    ∃ g : B, U.map (MulAut.conj g).toMonoidHom = (zpowers referenceInvolution).map j := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P,hP⟩ := (IsPGroup.of_card (p := 2) (n := 1) hu).exists_le_sylow
  obtain ⟨g,hg⟩ := exists_smul_eq B P (standardTwoSylow ρ hb)
  let L := U.map (MulAut.conj g).toMonoidHom
  have hL : Nat.card L = 2 := (card_map_of_injective (MulAut.conj g).injective).trans hu
  have hsub : L ≤ (V).map j := by
    change L ≤ (standardTwoSylow ρ hb).toSubgroup
    rw [← hg,Sylow.coe_subgroup_smul]
    exact map_mono hP
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := L) 2 (by rw [hL])
  have hxo : orderOf (x : B) = 2 := (orderOf_injective L.subtype L.subtype_injective x).trans hx
  obtain ⟨a,_,ha⟩ := hsub x.property
  have hao : orderOf a = 2 := ((orderOf_injective j SemidirectProduct.inr_injective a).symm.trans (congrArg orderOf ha)).trans hxo
  have hLx : L = (zpowers a).map j := by
    rw [MonoidHom.map_zpowers,ha]
    apply Eq.symm
    exact eq_of_le_of_card_ge (zpowers_le.mpr x.property) (by rw [Nat.card_zpowers,hxo,hL])
  obtain ⟨c,hc⟩ := Erdos1160.conjugate_involutions a referenceInvolution
    (by intro h; rw [h,orderOf_one] at hao; contradiction)
    (by intro h; have ht := reference_order; rw [h,orderOf_one] at ht; contradiction)
    (by rw [← sq,← hao,pow_orderOf_eq_one]) (by rw [← sq,← reference_order,pow_orderOf_eq_one])
  refine ⟨j c * g,?_⟩
  have hcomp : (MulAut.conj (j c * g)).toMonoidHom =
      ((MulAut.conj (j c)).toMonoidHom).comp (MulAut.conj g).toMonoidHom := by
    rw [map_mul]
    rfl
  rw [hcomp, ← map_map]
  change L.map (MulAut.conj (j c)).toMonoidHom = _
  rw [hLx,conjugate_right,MonoidHom.map_zpowers]
  exact congrArg (fun z => (zpowers z).map j) hc

private theorem split_even_stabilizer {k : ℕ} (K : Subgroup B)
    (hK : Nat.card K = 2^k * 9) (hw : Nat.card (K.comap ι) = 9) :
    ∃ U : Subgroup B, Nat.card U = 2^k ∧ K = (K.comap ι).map ι ⊔ U := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T : Sylow 2 K := default
  let U := T.toSubgroup.map K.subtype
  have hu : Nat.card U = 2^k := (card_map_of_injective K.subtype_injective).trans
    (sylow_card_index_of_card_eq_prime_pow_mul T hK (by decide)).1
  let W := (K.comap ι).map ι
  have hW : Nat.card W = 9 := (card_map_of_injective SemidirectProduct.inl_injective).trans hw
  have hle : W ⊔ U ≤ K := sup_le (map_comap_le _ _) (map_subtype_le T.toSubgroup)
  have hd1 : 2^k ∣ Nat.card (W ⊔ U : Subgroup B) := hu ▸ card_dvd_of_le (show U ≤ W ⊔ U from le_sup_right)
  have hd2 : 9 ∣ Nat.card (W ⊔ U : Subgroup B) := hW ▸ card_dvd_of_le (show W ≤ W ⊔ U from le_sup_left)
  have hcp : Nat.Coprime (2^k) 9 := (show Nat.Coprime 2 9 by decide).pow_left k
  exact ⟨U,hu,(eq_of_le_of_card_ge hle (hK ▸ Nat.le_of_dvd Nat.card_pos (hcp.mul_dvd_of_dvd_of_dvd hd1 hd2))).symm⟩

noncomputable def widthNineRaw (o : PlaneOrbit ρ) : Subgroup B :=
  letI := planeAction ρ
  o.out.val.map ι ⊔ (V).map j

def WidthNineTag := {o : PlaneOrbit ρ // (widthNineRaw ρ o).index = 9}

noncomputable def widthNineRep (u : WidthNineTag ρ) : Subgroup B := widthNineRaw ρ u.val

omit [Finite E] in
theorem widthNineRep_index (u : WidthNineTag ρ) : (widthNineRep ρ u).index = 9 := u.property

theorem card_widthNineTag_le (hn : Nat.card E = 27) (hcube : ∀ x : E, x^3 = 1)
    (hf : kleinFourFixedSubgroup ρ = ⊥) : Nat.card (WidthNineTag ρ) ≤ 4 := by
  let := planeAction ρ
  let : Finite (PlaneOrbit ρ) := inferInstanceAs (Finite (orbitRel.Quotient A (KernelPlane E)))
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (card_plane_orbits_le hn hcube ρ hf)

theorem exists_widthNineRep (hb : Nat.card B = 324) (K : Subgroup B) (hk : Nat.card K = 36)
    (hw : Nat.card (K.comap ι) = 9) :
    ∃ u : WidthNineTag ρ, ∃ g : B, K.map (MulAut.conj g).toMonoidHom = widthNineRep ρ u := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := planeAction ρ
  obtain ⟨U,hu,hK⟩ := split_even_stabilizer ρ (k := 2) K hk hw
  let S := (IsPGroup.of_card (p := 2) (n := 2) hu).toSylow (show ¬ 2 ∣ U.index by rw [index_eq_card_div,hb,hu]; decide)
  obtain ⟨g,hg⟩ := exists_smul_eq B S (standardTwoSylow ρ hb)
  have hU : U.map (MulAut.conj g).toMonoidHom = (V).map j := congrArg Sylow.toSubgroup hg
  let W : KernelPlane E := ⟨(K.comap ι).map (ρ g.right).toMonoidHom,
    (card_map_of_injective (ρ g.right).injective).trans hw⟩
  let o : PlaneOrbit ρ := Quotient.mk'' W
  have ho : o.out ∈ orbit A W := Quotient.exact' (show (Quotient.mk'' o.out : PlaneOrbit ρ) = Quotient.mk'' W from Quotient.out_eq' _)
  obtain ⟨a,ha⟩ := mem_orbit_iff.mp ho
  let v := j a * g
  have hcomp : (MulAut.conj v).toMonoidHom = ((MulAut.conj (j a)).toMonoidHom).comp (MulAut.conj g).toMonoidHom := by
    change (MulAut.conj (j a * g)).toMonoidHom = _
    rw [map_mul]
    rfl
  have hL : K.map (MulAut.conj v).toMonoidHom = widthNineRaw ρ o := by
    rw [hcomp,← map_map]
    nth_rw 1 [hK]
    rw [Subgroup.map_sup,conjugate_plane,hU,Subgroup.map_sup,conjugate_plane,conjugate_right]
    let : (V).Normal := alternatingGroup.normal_kleinFour (by simp)
    have hV : (V).map (MulAut.conj a).toMonoidHom = V := Subgroup.Normal.map_conj_eq (H := V) a
    rw [hV]
    have he : W.val.map (ρ a).toMonoidHom = o.out.val := congrArg Subtype.val ha
    change (W.val.map (ρ a).toMonoidHom).map ι ⊔ (V).map j = o.out.val.map ι ⊔ (V).map j
    rw [he]
  have hi : (widthNineRaw ρ o).index = 9 := by
    rw [← hL,index_eq_card_div,hb,card_map_of_injective (MulAut.conj v).injective,hk]
  exact ⟨⟨o,hi⟩,v,hL⟩

noncomputable def widthEighteenRaw (W : KernelPlane E) : Subgroup B :=
  W.val.map ι ⊔ (zpowers referenceInvolution).map j

def WidthEighteenTag := {W : KernelPlane E // (widthEighteenRaw ρ W).index = 18}

noncomputable def widthEighteenRep (u : WidthEighteenTag ρ) : Subgroup B := widthEighteenRaw ρ u.val

omit [Finite E] in
theorem widthEighteenRep_index (u : WidthEighteenTag ρ) : (widthEighteenRep ρ u).index = 18 := u.property

theorem card_widthEighteenTag_le (hn : Nat.card E = 27) (hcube : ∀ x : E, x^3 = 1) :
    Nat.card (WidthEighteenTag ρ) ≤ 13 :=
  (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (card_lines_and_planes hn hcube).2

theorem exists_widthEighteenRep (hb : Nat.card B = 324) (K : Subgroup B) (hk : Nat.card K = 18)
    (hw : Nat.card (K.comap ι) = 9) :
    ∃ u : WidthEighteenTag ρ, ∃ g : B, K.map (MulAut.conj g).toMonoidHom = widthEighteenRep ρ u := by
  obtain ⟨U,hu,hK⟩ := split_even_stabilizer ρ (k := 1) K hk hw
  obtain ⟨g,hg⟩ := normalize_two ρ hb U hu
  let W : KernelPlane E := ⟨(K.comap ι).map (ρ g.right).toMonoidHom,
    (card_map_of_injective (ρ g.right).injective).trans hw⟩
  have hh : K.map (MulAut.conj g).toMonoidHom = widthEighteenRaw ρ W := by
    nth_rw 1 [hK]
    rw [Subgroup.map_sup,conjugate_plane,hg]
    rfl
  exact ⟨⟨W,by rw [← hh,index_eq_card_div,hb,card_map_of_injective (MulAut.conj g).injective,hk]⟩,g,hh⟩

end Erdos1160.Order12960

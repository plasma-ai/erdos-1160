module

public import Erdos1160.BinaryStabilizerOrbitCatalogue
import Erdos1160.SylowCore

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

abbrev mixedOrbitTags {A : Type} [Group A] (T : Sylow 2 A) :=
  Sylow 3 A ⊕ (binaryOrbitTags T 8 × Sylow 3 A) ⊕ A

noncomputable def mixedOrbitStabilizer {A : Type} [Group A] (T : Sylow 2 A) : mixedOrbitTags T → Subgroup A :=
  Sum.elim (fun Q => T.toSubgroup ⊔ Q.toSubgroup)
    (Sum.elim (fun z => z.1.val.map T.toSubgroup.subtype ⊔ z.2.toSubgroup)
      (fun x => T.toSubgroup ⊔ zpowers x))

/-- Move a Sylow two subgroup of the stabilizer into a fixed Sylow two of the acting group. -/
private theorem mark_two_part {A X : Type} [Group A] [Finite A] [MulAction A X]
    (T : Sylow 2 A) (x : X) (R : Sylow 2 (stabilizer A x)) :
    ∃ y ∈ orbit A x, ∃ U : Subgroup T, U.map T.toSubgroup.subtype ≤ stabilizer A y ∧
      Nat.card U = Nat.card R ∧ Nat.card (stabilizer A y) = Nat.card (stabilizer A x) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := stabilizer A x
  let D := R.toSubgroup.map V.subtype
  obtain ⟨S, hDS⟩ := (R.isPGroup'.map V.subtype).exists_le_sylow
  obtain ⟨a, ha⟩ := exists_smul_eq A S T
  let y := a • x
  let f := (MulAut.conj a).toMonoidHom
  let B := D.map f
  have hBT : B ≤ T.toSubgroup := by
    rw [← ha,Sylow.coe_subgroup_smul]
    exact map_mono hDS
  let U := B.subgroupOf T.toSubgroup
  have he : U.map T.toSubgroup.subtype = B := map_subgroupOf_eq_of_le hBT
  have hV : D ≤ V := map_subtype_le _
  have hY : stabilizer A y = V.map f := stabilizer_smul_eq_stabilizer_map_conj _ _
  refine ⟨y,⟨a,rfl⟩,U,he ▸ hY.symm ▸ map_mono hV,?_,?_⟩
  · exact (Nat.card_congr (subgroupOfEquivOfLe hBT).toEquiv).trans
      ((card_map_of_injective (MulAut.conj a).injective).trans (card_map_of_injective V.subtype_injective))
  · rw [hY,card_map_of_injective (MulAut.conj a).injective]

theorem exists_order720_stabilizer_orbitProfile {A X : Type} [Group A] [Finite A] [Finite X]
    [MulAction A X] (T : Sylow 2 A) (hA : Nat.card A = 720) (hX : Nat.card X = 15)
    (hfree : ∀ x : X, ¬ 5 ∣ Nat.card (stabilizer A x)) :
    let K := mixedOrbitStabilizer T
    let w := threeOrbitWeight (α := Sylow 3 A) (β := binaryOrbitTags T 8 × Sylow 3 A) (γ := A) 3
    ∃ l : List (mixedOrbitTags T), (l.map w).sum = 3 ∧ ∃ e : OrbitProfileSpace K l ≃ X,
      ∀ (g : A) (i : Fin l.length) (q : A ⧸ K (l.get i)), e ⟨i,g • q⟩ = g • e ⟨i,q⟩ := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let K := mixedOrbitStabilizer T
  let w := threeOrbitWeight (α := Sylow 3 A) (β := binaryOrbitTags T 8 × Sylow 3 A) (γ := A) 3
  have hT : Nat.card T = 16 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 4) (k := 45) hA (by decide)).1
  have hcov (x : X) : ∃ y ∈ orbit A x, ∃ i, K i = stabilizer A y ∧ (K i).index = 5 * w i := by
    let V := stabilizer A x
    let R : Sylow 2 V := default
    obtain ⟨y,hy,U,hUY,hU,hYV⟩ := mark_two_part T x R
    let Y := stabilizer A y
    let B := U.map T.toSubgroup.subtype
    have hB : Nat.card B = Nat.card R := (card_map_of_injective T.toSubgroup.subtype_injective).trans hU
    have hBT : B ≤ T.toSubgroup := map_subtype_le _
    have hidx : Y.index ≤ 15 := by
      rw [← hX,show Y.index = Nat.card (orbit A y) from (Nat.card_congr (orbitEquivQuotientStabilizer A y)).symm]
      exact Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun z => z ∈ orbit A y))
    have hdiv := hA ▸ Y.card_subgroup_dvd_card
    have hm := Y.card_mul_index.trans hA
    have test : ∀ s ∈ (720 : ℕ).divisors, ¬5 ∣ s → 720 / s ≤ 15 → s = 144 ∨ s = 72 ∨ s = 48 := by decide +kernel
    have hj : 720 / Nat.card Y = Y.index := by rw [← hm,Nat.mul_div_cancel_left _ Nat.card_pos]
    have hh := test _ (Nat.mem_divisors.mpr ⟨hdiv,by decide⟩) (hfree y) (hj.symm ▸ hidx)
    let J : Sylow 3 Y := default
    let D := J.toSubgroup.map Y.subtype
    have hD : Nat.card D = Nat.card J := card_map_of_injective Y.subtype_injective
    have hDY : D ≤ Y := map_subtype_le _
    have hgen (bc dc : ℕ) (hb : Nat.card B = bc) (hd : Nat.card D = dc) (hc : bc.Coprime dc)
        (hbc : Nat.card Y = bc*dc) : B ⊔ D = Y := by
      apply eq_of_le_of_card_ge (sup_le hUY hDY)
      rw [hbc]
      exact Nat.le_of_dvd Nat.card_pos (hc.mul_dvd_of_dvd_of_dvd (hb ▸ card_dvd_of_le (show B ≤ B⊔D from le_sup_left))
        (hd ▸ card_dvd_of_le (show D ≤ B⊔D from le_sup_right)))
    have hfull (hb : Nat.card B = 16) : B = T.toSubgroup := eq_of_le_of_card_ge hBT ((hT.trans hb.symm).le)
    have hthree (hd : Nat.card D = 9) : ∃ P : Sylow 3 A, P.toSubgroup = D := by
      obtain ⟨P,hP⟩ := (J.isPGroup'.map Y.subtype).exists_le_sylow
      have hp : Nat.card P = 9 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 80) hA (by decide)).1
      exact ⟨P,(eq_of_le_of_card_ge hP ((hp.trans hd.symm).le)).symm⟩
    rcases hh with h | h | h
    · have hV : Nat.card V = 144 := hYV.symm.trans h
      have hb := hB.trans (sylow_card_index_of_card_eq_prime_pow_mul R (a := 4) (k := 9) hV (by decide)).1
      have hd := hD.trans (sylow_card_index_of_card_eq_prime_pow_mul J (a := 2) (k := 16) h (by decide)).1
      obtain ⟨P,hP⟩ := hthree hd
      have he : K (Sum.inl P) = Y := by
        change T.toSubgroup ⊔ P.toSubgroup = Y
        rw [← hfull hb,hP]
        exact hgen 16 9 hb hd (by decide) h
      exact ⟨y,hy,Sum.inl P,he,by rw [he,← hj,h]; rfl⟩
    · have hV : Nat.card V = 72 := hYV.symm.trans h
      have hb := hB.trans (sylow_card_index_of_card_eq_prime_pow_mul R (a := 3) (k := 9) hV (by decide)).1
      have hd := hD.trans (sylow_card_index_of_card_eq_prime_pow_mul J (a := 2) (k := 8) h (by decide)).1
      obtain ⟨P,hP⟩ := hthree hd
      let i : mixedOrbitTags T := Sum.inr (Sum.inl (⟨U,(card_map_of_injective T.toSubgroup.subtype_injective).symm.trans hb⟩, P))
      have he : K i = Y := by
        change B ⊔ P.toSubgroup = Y
        rw [hP]
        exact hgen 8 9 hb hd (by decide) h
      exact ⟨y,hy,i,he,by rw [he,← hj,h]; rfl⟩
    · have hV : Nat.card V = 48 := hYV.symm.trans h
      have hb := hB.trans (sylow_card_index_of_card_eq_prime_pow_mul R (a := 4) (k := 3) hV (by decide)).1
      have hd := hD.trans (sylow_card_index_of_card_eq_prime_pow_mul J (a := 1) (k := 16) h (by decide)).1
      obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := D) 3 (by rw [hd]; decide)
      have hzp : zpowers (z : A) = D := eq_of_le_of_card_ge (zpowers_le.mpr z.property)
        (by rw [Nat.card_zpowers,Subgroup.orderOf_coe,hz,hd]; decide)
      have he : K (Sum.inr (Sum.inr (z : A))) = Y := by
        change T.toSubgroup ⊔ zpowers (z : A) = Y
        rw [← hfull hb,hzp]
        exact hgen 16 3 hb hd (by decide) h
      exact ⟨y,hy,Sum.inr (Sum.inr (z : A)),he,by rw [he,← hj,h]; rfl⟩
  let : Fintype (Subgroup T) := Fintype.ofFinite _
  let : Fintype A := Fintype.ofFinite _
  let : Fintype (Sylow 3 A) := Fintype.ofFinite _
  obtain ⟨l,hl,e,he⟩ := exists_orbitProfileModel (n := 3) K w (by decide : 0 < 5)
    (by rintro (i | (i | i)) <;> simp [w,threeOrbitWeight]) hX hcov
  exact ⟨l,orbitProfileWords_weight _ hl,e,he⟩

end Erdos1160

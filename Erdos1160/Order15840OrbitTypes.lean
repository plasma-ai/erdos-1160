module

public import Erdos1160.Order15840FiveFixed
public import Erdos1160.BoundedOrbitCosets
import Mathlib.GroupTheory.IndexNormal

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order15840

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem stabilizer_card {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hg : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G)
    (P X : Sylow 11 G) (hx : X ≠ P) :
    let M := normalizer (P : Set G)
    Nat.card (stabilizer M X) = 1 ∨ Nat.card (stabilizer M X) = 2 ∨ Nat.card (stabilizer M X) = 5 ∨ Nat.card (stabilizer M X) = 10 := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let M := normalizer (P : Set G)
  let S := stabilizer M X
  have hd : Nat.card S ∣ 110 := S.card_subgroup_dvd_card.trans (dvd_of_eq (eleven hg hns P).2.2)
  have h11 : ¬ 11 ∣ Nat.card S := by
    intro hv
    obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := S) 11 hv
    let z : G := (v : M)
    have hz : orderOf z = 11 := (Subgroup.orderOf_coe (v : M)).trans ((Subgroup.orderOf_coe v).trans hv)
    let C := zpowers z
    have hc : Nat.card C = 11 := (Nat.card_zpowers _).trans hz
    have hpg : IsPGroup 11 C := IsPGroup.of_card (n := 1) (by simpa using hc)
    have he (R : Sylow 11 G) (hr : z ∈ normalizer (R : Set G)) : C = R.toSubgroup := by
      have hi := hpg.inf_normalizer_sylow R
      rw [inf_of_le_left (zpowers_le.mpr hr)] at hi
      exact eq_of_le_of_card_ge (hi.le.trans inf_le_right) ((eleven hg hns R).1.trans hc.symm).le
    have hP := he P (v : M).property
    have hX := he X (Sylow.smul_eq_iff_mem_normalizer.mp (show z • X = X from v.property))
    exact hx (Sylow.ext (hX.symm.trans hP))
  exact (by decide +kernel : ∀ i ∈ (110 : ℕ).divisors, ¬11 ∣ i → i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 10) _
    (Nat.mem_divisors.mpr ⟨hd,by decide⟩) h11

variable {A : Type} [Group A] [Finite A]

def rows (Q : Sylow 5 A) (T : Sylow 2 A) : Fin 5 → Subgroup A :=
  ![⊤,normalizer (Q : Set A),Q.toSubgroup,T.toSubgroup,⊥]

theorem marked_action {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G)
    (m : A ≃* normalizer (P : Set G)) (Q : Sylow 5 A) (T : Sylow 2 A) :
    ∃ (v : Fin 5 → Fin 15) (e : BoundedOrbitSpace (rows Q T) v ≃ Sylow 11 G),
      ∀ (a : A) x, e (a • x) = (m a : G) • e x := by
  classical
  let M := normalizer (P : Set G)
  let X := Sylow 11 G
  let f := M.subtype.comp m.toMonoidHom
  let _ : MulAction A X := MulAction.compHom X f
  have ha : Nat.card A = 110 := (Nat.card_congr m.toEquiv).trans (eleven hg hns P).2.2
  have hn (R : Sylow 5 A) : Nat.card (normalizer (R : Set A)) = 10 := by
    let D := R.mapSurjective (f := m.toMonoidHom) m.surjective
    have he := Subgroup.map_normalizer_eq_of_bijective R.toSubgroup (f := m.toMonoidHom) m.bijective
    have hc : Nat.card ((normalizer (R : Set A)).map m.toMonoidHom) = Nat.card (normalizer (R : Set A)) :=
      Subgroup.card_map_of_injective m.injective
    exact hc.symm.trans ((congrArg (fun H : Subgroup M => Nat.card H) he).trans (local_five hg hns P D).2.1)
  let Ω := orbitRel.Quotient A X
  let j : orbitRel.Quotient P.toSubgroup X → Ω := Quotient.map' id (by
    intro x y h
    obtain ⟨a,ha'⟩ := h
    let b : M := ⟨a,P.le_normalizer a.property⟩
    refine ⟨m.symm b,?_⟩
    change ((m (m.symm b) : M) : G) • y = x
    rw [m.apply_symm_apply]
    exact ha')
  have hj : Function.Surjective j := by
    intro o
    exact ⟨Quotient.mk'' o.out,Quotient.out_eq' o⟩
  have hc : Nat.card Ω ≤ 14 := (Nat.card_le_card_of_surjective j hj).trans_eq (eleven_orbits hg hns P)
  apply exists_bounded_orbit_cosets (X := X) (rows Q T) hc
  intro o
  let S := stabilizer A o.out
  by_cases hb : o.out = P
  · refine ⟨0,o.out,Quotient.out_eq' _,(eq_top_iff.mpr ?_).symm⟩
    intro a _
    exact hb ▸ Sylow.smul_eq_iff_mem_normalizer.mpr (m a).property
  have eS : S ≃ stabilizer M o.out := m.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
  have hs := stabilizer_card hg hns P o.out hb
  change Nat.card (stabilizer M o.out) = 1 ∨ _ at hs
  rw [← Nat.card_congr eS] at hs
  have moved (g : A) : Quotient.mk'' (g • o.out) = o := by
    apply Eq.trans _ (Quotient.out_eq' o)
    exact Quotient.sound' ⟨g,rfl⟩
  rcases hs with h|h|h|h
  · exact ⟨4,o.out,Quotient.out_eq' _,(Subgroup.card_eq_one.mp h).symm⟩
  · let U := (IsPGroup.of_card (p := 2) (n := 1) (show Nat.card S = 2^1 from h)).toSylow
      (show ¬ 2 ∣ S.index by rw [S.index_eq_card_div,h,ha]; decide)
    obtain ⟨g,hg'⟩ := exists_smul_eq A U T
    refine ⟨3,g • o.out,moved g,?_⟩
    change T.toSubgroup = _
    rw [stabilizer_smul_eq_stabilizer_map_conj,← hg']
    rfl
  · let U := (IsPGroup.of_card (p := 5) (n := 1) (show Nat.card S = 5^1 from h)).toSylow
      (show ¬ 5 ∣ S.index by rw [S.index_eq_card_div,h,ha]; decide)
    obtain ⟨g,hg'⟩ := exists_smul_eq A U Q
    refine ⟨2,g • o.out,moved g,?_⟩
    change Q.toSubgroup = _
    rw [stabilizer_smul_eq_stabilizer_map_conj,← hg']
    rfl
  · let U : Sylow 5 S := default
    obtain ⟨hu,hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul U (a := 1) (k := 2) h (by decide)
    let : U.toSubgroup.Normal := normal_of_index_eq_two hi
    let D := U.toSubgroup.map S.subtype
    have hD : Nat.card D = 5 := (card_map_of_injective S.subtype_injective).trans hu
    let R := (U.isPGroup'.map S.subtype).toSylow (show ¬ 5 ∣ D.index by rw [D.index_eq_card_div,ha,hD]; decide)
    have hle : S ≤ normalizer (R : Set A) := by
      have hh := Subgroup.le_normalizer_map S.subtype (H := U.toSubgroup)
      rw [U.toSubgroup.normalizer_eq_top,← MonoidHom.range_eq_map,S.range_subtype] at hh
      exact hh
    have he : S = normalizer (R : Set A) := eq_of_le_of_card_ge hle ((hn R).trans h.symm).le
    obtain ⟨g,hg'⟩ := exists_smul_eq A R Q
    refine ⟨1,g • o.out,moved g,?_⟩
    change normalizer (Q : Set A) = _
    rw [stabilizer_smul_eq_stabilizer_map_conj,show stabilizer A o.out = _ from he,← hg']
    exact (Subgroup.map_normalizer_eq_of_bijective R.toSubgroup (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).bijective).symm

end Erdos1160.Order15840

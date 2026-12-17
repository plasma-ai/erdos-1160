module

public import Erdos1160.Order12096NonsolvableCount
public import Erdos1160.Order12096SmallIndex
public import Erdos1160.Order12096MarkedThreeMover
public import Erdos1160.CentralizingThreeOrbitMover
public import Erdos1160.FortyTwoOrbitModel
public import Erdos1160.FortyTwoMarkedFixed
import Erdos1160.Order11520OrbitActions
import all Erdos1160.PointwiseSixArithmetic

/-! # Nonsolvable groups of order 12096 -/

@[expose] public section

open Equiv Subgroup MulAction Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem order12096_action_model (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 12096) (hns : ¬ Group.IsSolvable G) (P : Sylow 7 G)
    (h42 : Nat.card (normalizer (P : Set G)) = 42) (A : FiniteGrp.{0})
    (m : A ≃* normalizer (P : Set G)) :
    ∃ l ∈ fortyTwoWords A, ∃ t : CentralizingThreePartner
        (orbitMoverAction (fortyTwoStabilizer A) l 0 (fortyTwoThreeMark A)),
      Nonempty (G ≃* ↥((orbitMoverAction (fortyTwoStabilizer A) l 0).range ⊔ zpowers t.val)) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := normalizer (P : Set G)
  have hA : Nat.card A = 42 := (Nat.card_congr m.toEquiv).trans h42
  let u := fortyTwoThreeMark A
  let B := zpowers u
  have hB : Nat.card B = 3 := (Nat.card_zpowers u).trans (orderOf_fortyTwoThreeMark A hA)
  let R := (IsPGroup.of_card (p := 3) (n := 1) hB).toSylow (show ¬ 3 ∣ B.index by rw [index_eq_card_div,hA,hB]; decide)
  let U := B.map m.toMonoidHom
  let E := U.map N.subtype
  have hE : Nat.card E = 3 := (card_map_of_injective N.subtype_injective).trans ((card_map_of_injective m.injective).trans hB)
  obtain ⟨⟨y,hy,hgen⟩,hnot⟩ := order12096_marked_three_mover G hG hns P E hE (map_subtype_le _)
  have h3 : Nat.card (Sylow 3 A) = 7 := by
    have hd := R.card_dvd_index
    rw [(sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 14) hA (by decide)).2] at hd
    have ht : ∀ d ∈ (14 : ℕ).divisors, d ≡ 1 [MOD 3] → d = 1 ∨ d = 7 := by decide
    refine (ht _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) (card_sylow_modEq_one _ _)).resolve_left ?_
    intro he
    let : Subsingleton (Sylow 3 A) := Finite.card_le_one_iff_subsingleton.mp he.le
    let : B.Normal := R.normal_of_subsingleton
    let : U.Normal := (inferInstance : B.Normal).map _ m.surjective
    apply hnot
    apply (normal_subgroupOf_iff_le_normalizer (map_subtype_le U)).mp
    change ((U.map N.subtype).comap N.subtype).Normal
    rw [comap_map_eq_self_of_injective N.subtype_injective]
    infer_instance
  obtain ⟨J,h7,h56⟩ := order12096_exists_seven_free_small_index G hG hns
  let X := G ⧸ J
  let f := toPermHom G X
  let j := N.subtype.comp m.toMonoidHom
  let : MulAction A X := MulAction.compHom X j
  have hj : Function.Injective j := N.subtype_injective.comp m.injective
  have hstab (x : X) : ¬ 7 ∣ Nat.card (stabilizer A x) := by
    let o : X := QuotientGroup.mk 1
    obtain ⟨g,hg⟩ := exists_smul_eq G o x
    have hs : stabilizer G x = J.map (MulAut.conj g).toMonoidHom := by
      rw [← hg,stabilizer_smul_eq_stabilizer_map_conj,show stabilizer G o = J from stabilizer_quotient _]
    let k := (j.comp (stabilizer A x).subtype).codRestrict (stabilizer G x) (fun z => z.property)
    have hk : Function.Injective k := fun _ _ he => Subtype.ext (hj (congrArg (fun v : stabilizer G x => v.val) he))
    have hd := card_dvd_of_injective k hk
    rw [hs,card_map_of_injective (MulAut.conj g).injective] at hd
    exact fun h => h7 (h.trans hd)
  have hX : Nat.card X ≤ 56 := h56
  have hdiv : 7 ∣ Nat.card X := by
    have hprod := J.card_mul_index
    rw [hG] at hprod
    exact (Nat.prime_seven.dvd_mul.mp (hprod ▸ (by decide : 7 ∣ 12096))).resolve_left h7
  obtain ⟨n,hn⟩ := hdiv
  obtain ⟨l,hl,e,he⟩ := exists_fortyTwoOrbitModel A hA h3 X hn (by omega) hstab
  let e' := (Equiv.emptySum (Fin 0) _).trans e
  have hJ : J ≠ ⊤ := by intro he; rw [he,card_top,hG] at h7; exact h7 (by decide)
  have hf := faith_coset_of_simple J hJ
  have hu : orderOf (f (m u)) = 3 := (orderOf_injective f hf _).trans
    ((Subgroup.orderOf_coe (m u)).trans ((m.orderOf_eq _).trans (orderOf_fortyTwoThreeMark A hA)))
  have hc : Commute y (m u : G) := (mem_centralizer_iff.mp hy _ ⟨m u,⟨u,mem_zpowers u,rfl⟩,rfl⟩).symm
  refine ⟨l,hl,exists_centralizingThreePartner m f hf u y hc hgen hu (fixed_fortyTwoThreeMark_le A hA h3 X hX hstab)
    hX _ l e' ?_⟩
  rintro a (i | ⟨i,q⟩)
  · exact Fin.elim0 i
  · exact he a i q

theorem gWith_order12096_simple_le :
    gWith (fun G => IsSimpleGroup G) 12096 ≤ 8350049712444434666171337277440000 := by
  have h := gWith_le_centralizing_three_orbit_models (P := fun G => IsSimpleGroup G)
    (n := 12096) (h := 42) FortyTwoTag fortyTwoStabilizer fortyTwoThreeMark fortyTwoWords card_fortyTwoWords_le (by
      intro G hG hs
      let : IsSimpleGroup G := hs
      have hn : ¬ Group.IsSolvable G := by
        intro h
        let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
        have hp : Nat.Prime (Nat.card G) := IsSimpleGroup.prime_card
        rw [hG] at hp
        exact (by decide +kernel : ¬ Nat.Prime 12096) hp
      let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
      let P : Sylow 7 G := default
      have hm := (normalizer (P : Set G)).card_mul_index
      rw [← P.card_eq_index_normalizer,simple_order12096_sylow_sevens G hG hn,hG] at hm
      have h42 : Nat.card (normalizer (P : Set G)) = 42 := by omega
      exact ⟨_,h42,order12096_action_model G hG hn P h42⟩)
  exact h.trans (Nat.mul_le_mul_right _ g_forty_two_le_twelve)

theorem gWith_order12096_nonsolvable_unconditional_le :
    gWith (fun G => ¬ Group.IsSolvable G) 12096 ≤ 9044266048815805813449957446206736 :=
  gWith_order12096_nonsolvable_le.trans (Nat.add_le_add_right gWith_order12096_simple_le _)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order12096_nonsolvable_unconditional_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order12096_nonsolvable_unconditional_le

module

public import Erdos1160.Order7560QuarticFlags
public import Erdos1160.Order7560QuarticMoverCount
import all Erdos1160.Order7560QuarticFlags
public import Erdos1160.Order2520NormalizerPairModels
import all Erdos1160.Order2520NormalizerPairModels
import Erdos1160.Order2520SmallerMoverCount

@[expose] public section

open Equiv MulAction Subgroup Finset
open Erdos1160.Order2520
namespace Erdos1160.Order7560

abbrev shift : Perm (Fin 35) := rowPerm 0 1

private theorem shift_pow : shift^7 = 1 := Perm.ext (shift_seven_pow 0)

private theorem shift_support : shift.support.card = 35 := by
  have he : shift.support = univ := eq_univ_of_forall (fun x => Perm.mem_support.mpr (shift_moves 0 x).1)
  rw [he,card_univ,Fintype.card_fin]

private theorem pair_orbit (o : orbitRel.Quotient (zpowers shift) (Pairs (Fin 35))) :
    Nat.card o.orbit = 7 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P := zpowers shift
  have hP : IsPGroup 7 P := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [pow_one, Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one shift_pow)
  have hmove (b : Pairs (Fin 35)) : (⟨shift, mem_zpowers shift⟩ : P) • b ≠ b := by
    rintro he
    have hh := congrArg Subtype.val he
    obtain ⟨w,hw⟩ := b
    change w.map (normalizerRow 0 1) = w at hh
    induction w using Sym2.inductionOn with
    | _ x y =>
      rcases Sym2.eq_iff.mp hh with h | h
      · exact (shift_moves 0 x).1 h.1
      · exact (shift_moves 0 x).2 ((congrArg (normalizerRow 0 1) h.1).trans h.2)
  have : IsEmpty (fixedPoints P o.orbit) := ⟨fun y => by
    have hh := (mem_fixedPoints.mp y.property) (⟨shift, mem_zpowers shift⟩ : P)
    exact hmove y.val.val (congrArg Subtype.val hh)⟩
  have hm := hP.card_modEq_card_fixedPoints o.orbit
  rw [Nat.card_of_isEmpty (α := fixedPoints P o.orbit)] at hm
  have h7 := Nat.modEq_zero_iff_dvd.mp hm
  have hd : Nat.card o.orbit ∣ 7 := by
    induction o using Quotient.inductionOn' with
    | _ x =>
      have he := Nat.card_congr (orbitProdStabilizerEquivGroup P x)
      rw [Nat.card_prod] at he
      exact (show Nat.card (orbit P x) ∣ Nat.card P from ⟨_,he.symm⟩).trans
        (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one shift_pow)
  exact Nat.dvd_antisymm hd h7

attribute [local instance] subgroupConj

private theorem actual_mark (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 7560)
    (z t : G) (hz : orderOf z = 7) (ht : zpowers z ⊔ zpowers t = ⊤) :
    HasSevenGraphModel (zpowers shift) G := by
  classical
  obtain ⟨H,hH,hX,hconn,hd,hp,hf⟩ := actual_quartic_graph G hG
  let e₀ : Fin 35 ≃ Lines H := (Finite.equivFinOfCardEq hX).symm
  let f₀ := e₀.symm.permCongrHom.toMonoidHom.comp (toPermHom G (Lines H))
  have hfree (x : Lines H) : z • x ≠ x := by
    intro he
    have hm : z ∈ normalizer (x.val : Set G) := mem_normalizer_iff_map_conj_eq.mpr (congrArg Subtype.val he)
    have hh := (normalizer (x.val : Set G)).orderOf_dvd_natCard hm
    rw [normalizer_vertex hG (card_vertex hH x),card_vertex hH x,hz] at hh
    exact (by decide : ¬ 7 ∣ 216) hh
  have hs : (f₀ z).support.card = 35 := by
    rw [show (f₀ z).support = univ from eq_univ_of_forall (fun x => Perm.mem_support.mpr (fun hx =>
      hfree (e₀ x) (e₀.symm.injective (by simpa [f₀] using hx)))),card_univ,Fintype.card_fin]
  have hpow : (f₀ z)^7 = 1 := by rw [← map_pow,← hz,pow_orderOf_eq_one,map_one]
  obtain ⟨a,ha⟩ := isConj_iff.mp (conjugate_shift_of_support (f₀ z) shift hpow shift_pow hs shift_support)
  let e := a.symm.trans e₀
  let Γ := lineGraph H
  let Δ := Γ.comap e
  let η := SimpleGraph.Iso.comap e Γ
  let f := e.symm.permCongrHom.toMonoidHom.comp (toPermHom G (Lines H))
  have hfaith : Function.Injective f := e.symm.permCongrHom.injective.comp hf
  have he : f z = shift := by
    apply Perm.ext
    intro x
    exact congrArg (fun b : Perm (Fin 35) => b x) ha
  have hmem (g : G) : f g ∈ graphPerms Δ := by
    intro x y
    change Γ.Adj (e (e.symm (g • e x))) (e (e.symm (g • e y))) ↔ Γ.Adj (e x) (e y)
    simpa only [e.apply_symm_apply] using hp g (e x) (e y)
  have ha' : Admissible (zpowers shift) Δ := by
    refine ⟨η.connected_iff.mpr hconn, fun x => ?_, zpowers_le.mpr (he ▸ hmem z)⟩
    exact (Nat.card_congr (η.mapNeighborSet x)).trans (hd (e x))
  have hr : f.range = zpowers shift ⊔ zpowers (f t) := by
    rw [← Subgroup.map_top,← ht,Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers,he]
  exact ⟨Δ,ha',⟨f t,hmem t⟩,⟨(MonoidHom.ofInjective hfaith).trans (MulEquiv.subgroupCongr hr)⟩⟩

theorem simple_count_of_seven_generator
    (gen : ∀ G : FiniteGrp.{0}, IsSimpleGroup G → Nat.card G = 7560 →
      ∃ z t : G, orderOf z = 7 ∧ zpowers z ⊔ zpowers t = ⊤) :
    gWith (fun G => IsSimpleGroup G) 7560 ≤ 2822326781995470563573760 := by
  apply (Set.ncard_le_ncard (s := classesWith (fun G => IsSimpleGroup G) 7560)
    (t := classesWith (HasSevenGraphModel (zpowers shift)) 7560) ?_ (classesWith_finite _ _)).trans
    (gWith_quartic_seven_model_le _ pair_orbit)
  rintro _ ⟨G,⟨hG,hs⟩,rfl⟩
  let : IsSimpleGroup G := hs
  obtain ⟨z,t,hz,ht⟩ := gen G hs hG
  exact ⟨G,⟨hG,actual_mark G hG z t hz ht⟩,rfl⟩

end Erdos1160.Order7560

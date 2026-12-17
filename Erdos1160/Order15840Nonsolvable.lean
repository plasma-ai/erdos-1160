module

public import Erdos1160.BoundedOrbitMatchingCount
public import Erdos1160.Order15840OrbitTypes
public import Erdos1160.Order15840FreeMover
public import Erdos1160.Order15840ProperLifts
import all Erdos1160.Order3960RadicalQuotients

public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order15840

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {A : Type} [Group A] [Finite A]

private theorem cover (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 15840)
    (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G) (m : A ≃* normalizer (P : Set G))
    (Q : Sylow 5 A) (T : Sylow 2 A) (z : A) (hz : orderOf z = 5) (hqz : zpowers z = Q.toSubgroup) :
    ∃ v : Fin 5 → Fin 15, let S := BoundedOrbitSpace (rows Q T) v
      let c := toPermHom A S z
      Nat.card S = 144 ∧ orderOf c = 5 ∧ Nat.card (Function.fixedPoints c) = 4 ∧
        ∃ t : Order7920.Mover c, Nonempty (G ≃* ↥((toPermHom A S).range ⊔ zpowers t.val.val)) := by
  classical
  let M := normalizer (P : Set G)
  obtain ⟨v,e,he⟩ := marked_action hg hns P m Q T
  let S := BoundedOrbitSpace (rows Q T) v
  let u := toPermHom G (Sylow 11 G)
  let f := e.symm.permCongrHom.toMonoidHom.comp u
  have hX := (eleven hg hns P).2.1
  have hfi : Function.Injective f := e.symm.permCongrHom.injective.comp
    (injective_sylow_action_of_simple (by rw [hX]; decide))
  have fe (g : G) (x : S) : e (f g x) = g • e x := e.apply_symm_apply _
  have hma (a : A) : f (m a : G) = toPermHom A S a := Equiv.ext (fun x =>
    e.injective ((fe _ _).trans (he a x).symm))
  have hM : M.map f = (toPermHom A S).range := by
    ext p
    constructor
    · rintro ⟨g,hgm,rfl⟩
      refine ⟨m.symm ⟨g,hgm⟩,?_⟩
      rw [← hma,m.apply_symm_apply]
    · rintro ⟨a,rfl⟩
      exact ⟨m a,(m a).property,hma a⟩
  let q : G := m z
  have hq : orderOf q = 5 := (Subgroup.orderOf_coe (m z)).trans ((m.orderOf_eq z).trans hz)
  let R := Q.mapSurjective (f := m.toMonoidHom) m.surjective
  have hqR : zpowers q = R.toSubgroup.map M.subtype := by
    change _ = (Q.toSubgroup.map m.toMonoidHom).map M.subtype
    rw [← hqz,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    rfl
  obtain ⟨h4,t,ht,htN,htF⟩ := five_mover_data hg hns P R hq hqR
  have hgen : M ⊔ zpowers t = ⊤ := by
    apply (maximal_eleven hg hns P).2
    apply lt_of_le_not_ge le_sup_left
    intro hh
    exact htF P (Sylow.smul_eq_iff_mem_normalizer.mpr ((le_sup_right.trans hh) (mem_zpowers t)))
  let c := toPermHom A S z
  have hc : f q = c := hma z
  have htN' : f t ∈ normalizer (zpowers c : Set (Perm S)) := by
    have hn := Subgroup.le_normalizer_map f (Subgroup.mem_map_of_mem f htN)
    rwa [MonoidHom.map_zpowers,hc] at hn
  have htF' (x : S) : f t x ≠ x := fun hx => htF (e x) ((fe t x).symm.trans (congrArg e hx))
  have hfix : Nat.card (Function.fixedPoints c) = 4 := by
    refine (Nat.card_congr (e.subtypeEquiv (p := fun x => c x = x) (q := fun x => q • x = x) ?_)).trans h4
    intro x
    rw [← hc,← fe,e.injective.eq_iff]
  let w : Order7920.Mover c := ⟨⟨f t,by rw [← map_pow,← ht,pow_orderOf_eq_one,map_one],htF'⟩,htN'⟩
  have hr : f.range = (toPermHom A S).range ⊔ zpowers (f t) := by
    rw [← Subgroup.map_top,← hgen,Subgroup.map_sup,hM,MonoidHom.map_zpowers]
  exact ⟨v,(Nat.card_congr e).trans hX,(congrArg orderOf hc).symm.trans ((orderOf_injective f hfi q).trans hq),hfix,w,
    ⟨(MonoidHom.ofInjective hfi).trans (MulEquiv.subgroupCongr hr)⟩⟩

private theorem nonsolvable {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hg : Nat.card G = 15840) :
    ¬ Group.IsSolvable G := by
  intro hh
  let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hh)
  have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
  rw [hg] at hp
  have hd := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 15840)
  omega

theorem simple_count : gWith (fun G => IsSimpleGroup G) 15840 ≤ 5936085358712840080261230468750 := by
  classical
  let C := classesWith (fun G => IsSimpleGroup G) 15840
  by_cases hn : C.Nonempty
  swap
  · change C.ncard ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty]
    exact Nat.zero_le _
  obtain ⟨_,G₀,⟨hg₀,hi₀⟩,rfl⟩ := hn
  let : IsSimpleGroup G₀ := hi₀
  let P₀ : Sylow 11 G₀ := default
  obtain ⟨m₀⟩ := normalizer_model hg₀ (nonsolvable hg₀) P₀
  let A := ↥Order7920.CycleNormalizer
  have hA : Nat.card A = 110 := (Nat.card_congr m₀.toEquiv).trans (eleven hg₀ (nonsolvable hg₀) P₀).2.2
  let Q : Sylow 5 A := default
  let T : Sylow 2 A := default
  have hq : Nat.card Q = 5 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 22) hA (by decide)).1
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := Q) 5 (by rw [hq])
  have hz' := (Subgroup.orderOf_coe z).trans hz
  have hQ : zpowers (z : A) = Q.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers,hz',hq])
  apply (gWith_le_bounded_orbit_matchings (b := 14) (rows Q T) (z : A) ?_).trans_eq (by decide)
  intro G hg hi
  let : IsSimpleGroup G := hi
  let P : Sylow 11 G := default
  obtain ⟨m⟩ := normalizer_model hg (nonsolvable hg) P
  exact cover G hg (nonsolvable hg) P m Q T z hz' hQ

end Erdos1160.Order15840

namespace Erdos1160.SeedFourteen

theorem nonsolvable_order15840_le :
    gWith (fun G => ¬ Group.IsSolvable G) 15840 ≤ 8891265054825915799282083505051 :=
  nonsolvable_order15840_le_simple_add.trans ((Nat.add_le_add_right Order15840.simple_count _).trans_eq (by decide))

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order15840_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order15840_le

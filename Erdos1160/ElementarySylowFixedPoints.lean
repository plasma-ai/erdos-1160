module

public import Erdos1160.Order25920SmallDegree
import Mathlib.GroupTheory.Subgroup.Center

/-! # Fixed points of elements in abelian Sylow subgroups at degree 40 -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order25920

variable {G V : Type*} [Group G] [Finite G] [MulAction G V] [Finite V]

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- A nonidentity element of an abelian Sylow lies in at most eight Sylows
when every proper subgroup has index at least 40. -/
theorem card_sylows_containing_le_eight [IsSimpleGroup G] (hG : Nat.card G = 25920)
    (large : ∀ H : Subgroup G, H ≠ ⊤ → 40 ≤ H.index)
    (abelian : ∀ S : Sylow 3 G, IsMulCommutative S) (z : G) (hz : orderOf z = 3)
    (P : Sylow 3 G) (hP : z ∈ P) : Nat.card {S : Sylow 3 G // z ∈ S} ≤ 8 := by
  let C := centralizer ({z} : Set G)
  have proper : C ≠ ⊤ := by
    intro top
    have center := centralizer_eq_top_iff_subset.mp top (Set.mem_singleton z)
    let : (zpowers z).Normal := normal_of_le_center (zpowers_le.mpr center)
    have card : Nat.card (zpowers z) = 3 := (Nat.card_zpowers z).trans hz
    rcases Subgroup.Normal.eq_bot_or_eq_top (zpowers z) with eq | eq
    · rw [eq,card_bot] at card; contradiction
    · rw [eq,card_top,hG] at card; contradiction
  have into (S : Sylow 3 G) (mem : z ∈ S) : S.toSubgroup ≤ C := by
    intro x hx
    let : IsMulCommutative S := abelian S
    exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
      (IsMulCommutative.is_comm.comm (⟨x,hx⟩ : S) (⟨z,mem⟩ : S)))
  let f (S : {S : Sylow 3 G // z ∈ S}) := S.val.subtype (into S.val S.property)
  have card := Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (Sylow.subtype_injective h))
  let T := P.subtype (into P hP)
  have hp : Nat.card P = 81 := by rw [P.card_eq_multiplicity,hG]; decide +kernel
  have size : Nat.card T = 81 := (Nat.card_congr (subgroupOfEquivOfLe (into P hP)).toEquiv).trans hp
  have c := T.toSubgroup.card_mul_index
  rw [size] at c
  have bound := (Nat.mul_le_mul_left (Nat.card C) (large C proper)).trans_eq
    (C.card_mul_index.trans hG)
  have sc := Nat.le_of_dvd (Nat.pos_of_ne_zero T.toSubgroup.index_ne_zero_of_finite) T.card_dvd_index
  omega

omit [Finite V] in
/-- Each vertex fixed by an element of order three has an incident Sylow containing it. -/
private theorem exists_incident_sylow_of_fixed
    (has : ∀ v : V, ∃ S : Sylow 3 G, S.toSubgroup ≤ stabilizer G v)
    {z : G} (hz : orderOf z = 3) (v : fixedBy V z) :
    ∃ S : Sylow 3 G, z ∈ S ∧ S.toSubgroup ≤ stabilizer G v.val := by
  let K := stabilizer G v.val
  let x : K := ⟨z,v.property⟩
  have hx : Nat.card (zpowers x) = 3 ^ 1 := (Nat.card_zpowers x).trans
    ((orderOf_coe x).symm.trans (hz.trans (by decide : 3 = 3^1)))
  obtain ⟨T,hT⟩ := (IsPGroup.of_card hx).exists_le_sylow
  obtain ⟨S,hS⟩ := has v.val
  obtain ⟨a,ha⟩ := exists_smul_eq K (S.subtype hS) T
  rw [Sylow.smul_subtype] at ha
  refine ⟨a.val • S,?_,Sylow.smul_le hS a⟩
  have mem := hT (mem_zpowers x)
  rw [← ha] at mem
  exact mem

/-- Unique Sylow-fixed points make the incidence map on element-fixed
vertices injective. The congruence modulo three improves eight to seven. -/
theorem fixedBy_seven_of_unique_sylow [IsSimpleGroup G] (hG : Nat.card G = 25920)
    (hV : Nat.card V = 40) (large : ∀ H : Subgroup G, H ≠ ⊤ → 40 ≤ H.index)
    (abelian : ∀ S : Sylow 3 G, IsMulCommutative S)
    (has : ∀ v : V, ∃ S : Sylow 3 G, S.toSubgroup ≤ stabilizer G v)
    (unique : ∀ (S : Sylow 3 G) (v w : V), S.toSubgroup ≤ stabilizer G v →
      S.toSubgroup ≤ stabilizer G w → v = w)
    (P : Sylow 3 G) (z : P) (hz : orderOf z = 3) : Nat.card (fixedBy V z) ≤ 7 := by
  have ord : orderOf z.val = 3 := (orderOf_coe z).trans hz
  let choose (v : fixedBy V z.val) := (exists_incident_sylow_of_fixed has ord v).choose
  have spec (v : fixedBy V z.val) : z.val ∈ choose v ∧ (choose v).toSubgroup ≤ stabilizer G v.val :=
    (exists_incident_sylow_of_fixed has ord v).choose_spec
  let f (v : fixedBy V z.val) : {S : Sylow 3 G // z.val ∈ S} := ⟨choose v,(spec v).1⟩
  have inj : Function.Injective f := by
    intro v w he
    have eq : choose v = choose w := congrArg Subtype.val he
    exact Subtype.ext (unique _ _ _ (spec v).2 (eq.symm ▸ (spec w).2))
  have cap := (Nat.card_le_card_of_injective f inj).trans
    (card_sylows_containing_le_eight hG large abelian z.val ord P z.property)
  let K := zpowers z.val
  have size : Nat.card K = 3 ^ 1 := (Nat.card_zpowers _).trans (ord.trans (by decide))
  have mod := (IsPGroup.of_card size).card_modEq_card_fixedPoints V
  have eq : fixedPoints K V = fixedBy V z.val := by
    ext x
    change (∀ k : K, k.val • x = x) ↔ z.val • x = x
    exact ⟨fun h => h ⟨z.val,mem_zpowers _⟩, fun h k => (zpowers_le.mpr
      (show z.val ∈ stabilizer G x from h)) k.property⟩
  rw [eq,hV] at mod
  change 40 % 3 = Nat.card (fixedBy V z.val) % 3 at mod
  change Nat.card (fixedBy V z.val) ≤ 7
  omega

end Erdos1160.Order25920

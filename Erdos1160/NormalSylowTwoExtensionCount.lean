module

public import Erdos1160.NormalSubgroupLiftChart
public import Erdos1160.OddExtensionNormalTwoLifts

/-!
# Counting extensions by a marked normal Sylow two subgroup

The marked generators of the normal Sylow two subgroup consist of a
generator, its conjugate by a cubic lift, and a central involution. The
conjugate needs no new action coordinate. If the generator has order four,
its square supplies the central involution coordinate as well.
-/

@[expose] public section

namespace Erdos1160

local instance normalSylowTwoExtension_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private structure LiftChart (N Q E : FiniteGrp.{0}) (P : Sylow 2 Q)
    [P.toSubgroup.Normal] (z : Q) (T : Sylow 2 (MulAut N)) where
  extension : GroupExtension N E Q
  lift : P →* E
  rotation : E
  cube : N
  lift_projects : ∀ u : P, extension.rightHom (lift u) = u.val
  rotation_projects : extension.rightHom rotation = z
  lift_conjugates : ∀ u : P, rotation * lift u * rotation⁻¹ =
    lift (MulAut.conjNormal (H := P.toSubgroup) z u)
  lift_action_mem : ∀ u : P, extension.conjAct (lift u) ∈ T.toSubgroup
  rotation_cube : rotation ^ 3 = extension.inl cube

private noncomputable def LiftChart.action
    {N Q E : FiniteGrp.{0}} {P : Sylow 2 Q} [P.toSubgroup.Normal]
    {z : Q} {T : Sylow 2 (MulAut N)} (s : LiftChart N Q E P z T) : P →* T :=
  (s.extension.conjAct.comp s.lift).codRestrict T.toSubgroup s.lift_action_mem

private theorem exists_liftChart
    {N Q E : FiniteGrp.{0}} (S : GroupExtension N E Q)
    (hN : IsPGroup 3 N) (P : Sylow 2 Q) [P.toSubgroup.Normal]
    {z : Q} (hz : z ^ 3 = 1) (T : Sylow 2 (MulAut N)) :
    Nonempty (LiftChart N Q E P z T) := by
  obtain ⟨S', l, y, hl, hy, hconj, hmem⟩ :=
    exists_normalized_lift_normal_sylow_two S hN P z T
  have hpow : y ^ 3 ∈ S'.inl.range := by
    rw [S'.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, hy, hz]
  obtain ⟨c, hc⟩ := hpow
  exact ⟨⟨S', l, y, c, hl, hy, hconj, hmem, hc.symm⟩⟩

private theorem mulEquiv_of_liftChart
    {N Q E E' : FiniteGrp.{0}} {P : Sylow 2 Q} [P.toSubgroup.Normal]
    {z : Q} {T : Sylow 2 (MulAut N)} {u c : P}
    (hcard : Nat.card Q = Nat.card P * 3) (hgenQ : P.toSubgroup ⊔ Subgroup.zpowers z = ⊤)
    (hgenP : Subgroup.closure ({u, MulAut.conjNormal (H := P.toSubgroup) z u, c} : Set P) = ⊤)
    (s : LiftChart N Q E P z T) (t : LiftChart N Q E' P z T)
    (hu : s.action u = t.action u) (hc : s.action c = t.action c)
    (hrot : s.extension.conjAct s.rotation = t.extension.conjAct t.rotation)
    (hpow : s.cube = t.cube) : Nonempty (E ≃* E') := by
  let δ := MulAut.conjNormal (H := P.toSubgroup) z
  have hLift (v : P) (hv : s.action v = t.action v) :
      s.extension.conjAct (s.lift v) = t.extension.conjAct (t.lift v) :=
    congrArg Subtype.val hv
  have hδ : s.extension.conjAct (s.lift (δ u)) = t.extension.conjAct (t.lift (δ u)) := by
    rw [← s.lift_conjugates u, ← t.lift_conjugates u]
    simp only [map_mul, map_inv, hrot, hLift u hu]
  have hAll : s.extension.conjAct.comp s.lift = t.extension.conjAct.comp t.lift := by
    apply MonoidHom.eq_of_eqOn_dense hgenP
    intro p hp
    change p ∈ ({u, δ u, c} : Set P) at hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with he | he | he
    · subst p
      exact hLift u hu
    · subst p
      exact hδ
    · subst p
      exact hLift c hc
  exact mulEquiv_of_same_normal_subgroup_lift_data s.extension t.extension P.toSubgroup z
    (d := 3) (by decide) hcard hgenQ s.lift t.lift s.rotation t.rotation s.cube
    s.lift_projects t.lift_projects s.rotation_projects t.rotation_projects
    (fun u => DFunLike.congr_fun hAll u) hrot
    (fun p => ⟨δ p, s.lift_conjugates p, t.lift_conjugates p⟩)
    s.rotation_cube (hpow.symm ▸ t.rotation_cube)

/-- A fixed marked quotient contributes one rotation action and one cubic
kernel value, together with either two involution coordinates or one Sylow
two coordinate. -/
theorem gWith_normal_sylow_two_quotient_extension_le
    (N Q : FiniteGrp.{0}) (hN : IsPGroup 3 N) (P : Sylow 2 Q) [P.toSubgroup.Normal]
    {z : Q} (hz : z ^ 3 = 1) {u c : P}
    (hcard : Nat.card Q = Nat.card P * 3) (hgenQ : P.toSubgroup ⊔ Subgroup.zpowers z = ⊤)
    (hgenP : Subgroup.closure ({u, MulAut.conjNormal (H := P.toSubgroup) z u, c} : Set P) = ⊤)
    (hu : u ^ 2 = 1 ∨ u ^ 2 = c) (hc : c ^ 2 = 1) (T : Sylow 2 (MulAut N)) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      max (Nat.card {t : T // t ^ 2 = 1} ^ 2) (Nat.card T) *
        (Nat.card (MulAut N) * Nat.card N) := by
  classical
  let F (E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  let X := classesWith F (Nat.card N * Nat.card Q)
  let I := {t : T // t ^ 2 = 1}
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, cls E = x.val ∧
      Nonempty (LiftChart N Q E P z T) := by
    obtain ⟨E, ⟨_, ⟨S⟩⟩, hcls⟩ := x.property
    exact ⟨E, hcls, exists_liftChart S hN P hz T⟩
  choose E hcls hs using hrep
  let s (x : X) := (hs x).some
  let rot (x : X) : MulAut N := (s x).extension.conjAct (s x).rotation
  let cw (x : X) : N := (s x).cube
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hinj (x y : X) (hu : (s x).action u = (s y).action u)
      (hc : (s x).action c = (s y).action c) (hr : rot x = rot y) (hw : cw x = cw y) : x = y := by
    apply Subtype.ext
    exact (hcls x).symm.trans (((cls_eq_iff _ _).mpr
      (mulEquiv_of_liftChart hcard hgenQ hgenP (s x) (s y) hu hc hr hw)).trans (hcls y))
  rcases hu with h | h
  · let code (x : X) : (I × I) × (MulAut N × N) :=
      ((⟨(s x).action u, by rw [← map_pow, h, map_one]⟩,
        ⟨(s x).action c, by rw [← map_pow, hc, map_one]⟩), rot x, cw x)
    have hi : Function.Injective code := by
      intro x y hxy
      exact hinj x y (congrArg (fun a => a.1.1.val) hxy) (congrArg (fun a => a.1.2.val) hxy)
        (congrArg (fun a => a.2.1) hxy) (congrArg (fun a => a.2.2) hxy)
    calc
      _ = Nat.card X := rfl
      _ ≤ Nat.card ((I × I) × (MulAut N × N)) := Nat.card_le_card_of_injective code hi
      _ = Nat.card I ^ 2 * (Nat.card (MulAut N) * Nat.card N) := by rw [Nat.card_prod, Nat.card_prod,
        Nat.card_prod, pow_two]
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left _ _)
  · let code (x : X) : T × (MulAut N × N) := ((s x).action u, rot x, cw x)
    have hi : Function.Injective code := by
      intro x y hxy
      have hu' : (s x).action u = (s y).action u := congrArg Prod.fst hxy
      have hc' : (s x).action c = (s y).action c := by rw [← h, map_pow, map_pow, hu']
      exact hinj x y hu' hc' (congrArg (fun a => a.2.1) hxy) (congrArg (fun a => a.2.2) hxy)
    calc
      _ = Nat.card X := rfl
      _ ≤ Nat.card (T × (MulAut N × N)) := Nat.card_le_card_of_injective code hi
      _ = Nat.card T * (Nat.card (MulAut N) * Nat.card N) := by rw [Nat.card_prod, Nat.card_prod]
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)

end Erdos1160

/-- info: 'Erdos1160.gWith_normal_sylow_two_quotient_extension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_sylow_two_quotient_extension_le

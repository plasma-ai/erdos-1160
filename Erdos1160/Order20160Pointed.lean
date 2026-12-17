module

public import Erdos1160.Order20160SmallCount

/-!
# Counting transitive actions with two generators

Conjugate a generating pair by every permutation and mark the image
of one point. The pair determines the group up to isomorphism.
Transitivity makes the conjugating permutation unique once the image
of that point is fixed.
-/

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.Order20160

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def PairAction (G : FiniteGrp.{0}) : Prop :=
  (∃ H : Subgroup G, H.index = 56) ∧
  ∃ a b : G, orderOf a = 3 ∧ orderOf b = 7 ∧ zpowers a ⊔ zpowers b = ⊤

private abbrev X := Fin 56
private abbrev Y (p : ℕ) := {g : Perm X // orderOf g = p}
private abbrev Classes := classesWith (fun G => IsSimpleGroup G ∧ PairAction G) 20160

private def mark {p : ℕ} (s : Perm X) (a : Y p) : Y p :=
  ⟨MulAut.conj s a.val, (MulEquiv.orderOf_eq (MulAut.conj s) _).trans a.property⟩

private theorem exists_marks (c : Classes) :
    ∃ (a : Y 3) (b : Y 7), (∀ i : X, ∃ w ∈ zpowers a.val ⊔ zpowers b.val, w 0 = i) ∧
    ∀ s : Perm X,
      cls (FiniteGrp.of ↥(zpowers (mark s a).val ⊔ zpowers (mark s b).val)) = c.val := by
  obtain ⟨G, ⟨_, hs, ⟨H, hd⟩, a, b, ha, hb, hgen⟩, hcls⟩ := c.property
  let : IsSimpleGroup G := hs
  have hH : H ≠ ⊤ := by intro he; rw [he, index_top] at hd; contradiction
  let f := MulAction.toPermHom G (G ⧸ H)
  let e := (Finite.equivFin (G ⧸ H)).trans (finCongr (H.index_eq_card.symm.trans hd))
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
  let j : G →* Perm X := e.permCongrHom.toMonoidHom.comp f
  have hj : Function.Injective j := e.permCongrHom.injective.comp
    ((MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hc))
  refine ⟨⟨j a, (orderOf_injective j hj a).trans ha⟩,
    ⟨j b, (orderOf_injective j hj b).trans hb⟩, fun i => ?_, fun s => ?_⟩
  · obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (e.symm 0) (e.symm i)
    have hm := congrArg (Subgroup.map j) hgen
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers,
      ← MonoidHom.range_eq_map] at hm
    refine ⟨j g, hm.symm ▸ (show j g ∈ j.range from ⟨g, rfl⟩), ?_⟩
    change e (g • e.symm 0) = i
    rw [hg, e.apply_symm_apply]
  · let k := (MulAut.conj s).toMonoidHom.comp j
    have hi : Function.Injective k := (MulAut.conj s).injective.comp hj
    have hm := congrArg (Subgroup.map k) hgen
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers,
      ← MonoidHom.range_eq_map] at hm
    exact ((cls_eq_iff G _).mpr
      ⟨(MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hm.symm)⟩).symm.trans hcls

theorem pointed_count : gWith (fun G => IsSimpleGroup G ∧ PairAction G) 20160 ≤ 2 ^ 136 := by
  classical
  choose a b ht hc using exists_marks
  let code (v : Classes × Perm X) := (mark v.2 (a v.1), mark v.2 (b v.1), v.2 0)
  have hi : Function.Injective code := by
    rintro ⟨c, s⟩ ⟨d, t⟩ he
    obtain ⟨ha, hb, hp⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    have hcd : c = d := by
      apply Subtype.ext
      rw [← hc c s, ← hc d t, ha, hb]
    subst d
    have hle : zpowers (a c).val ⊔ zpowers (b c).val ≤
        (MulAut.conj s).toMonoidHom.eqLocus (MulAut.conj t).toMonoidHom :=
      sup_le (zpowers_le.mpr (congrArg Subtype.val ha)) (zpowers_le.mpr (congrArg Subtype.val hb))
    have hst : s = t := by
      apply Equiv.ext
      intro i
      obtain ⟨w, hw, rfl⟩ := ht c i
      have hconj : s * w * s⁻¹ = t * w * t⁻¹ := hle hw
      change s 0 = t 0 at hp
      have hh : (s * w * s⁻¹) (s 0) = (t * w * t⁻¹) (t 0) := by rw [hconj, hp]
      simpa using hh
    rw [hst]
  have h := Nat.card_le_card_of_injective code hi
  rw [Nat.card_prod, Nat.card_perm, Nat.card_prod, Nat.card_prod, Nat.card_fin] at h
  have h3 := card_prime_order_permutations_le 56 Nat.prime_three
  have h7 := card_prime_order_permutations_le 56 Nat.prime_seven
  have hu := h.trans (Nat.mul_le_mul h3 (Nat.mul_le_mul_right 56 h7))
  rw [Nat.card_coe_set_eq] at hu
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos 56)
  exact hu.trans (by decide +kernel)

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.pointed_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.pointed_count

module

public import Erdos1160.Order7920MatchingNormalizer
import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order7920

abbrev Mover {X : Type*} (c : Perm X) :=
  {t : FreeMatching X // t.val ∈ normalizer (zpowers c : Set (Perm X))}

private theorem cycle_shape {X : Type*} [Fintype X] [DecidableEq X] (c : Perm X)
    (hc : orderOf c = 5) (hd : Fintype.card X = 144) (hf : Nat.card (Function.fixedPoints c) = 4) :
    c.cycleType = Multiset.replicate 28 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ht := Perm.cycleType_of_pow_prime_eq_one (hc ▸ pow_orderOf_eq_one c)
  have hle := c.sum_cycleType_le
  rw [Nat.card_eq_fintype_card,Perm.card_fixedPoints,hd] at hf
  rw [hd] at hle
  have hsum : c.cycleType.sum = 140 := by omega
  rw [ht,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hsum
  simpa only [show c.cycleType.card = 28 by omega] using ht

theorem card_mover {X : Type*} [Finite X] (c : Perm X) (hc : orderOf c = 5)
    (hd : Nat.card X = 144) (hfix : Nat.card (Function.fixedPoints c) = 4) :
    Nat.card (Mover c) ≤ 7817067139045715332031250 := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have h144 : Nat.card Points = 144 := by simp [Points]
  let e := (Finite.equivFin X).trans ((finCongr (hd.trans h144.symm)).trans (Finite.equivFin Points).symm)
  let f := e.permCongrHom
  have hfix' : Nat.card (Function.fixedPoints (f c)) = 4 := by
    let j : Function.fixedPoints c ≃ Function.fixedPoints (f c) :=
      e.subtypeEquiv (fun x => by change c x = x ↔ e (c (e.symm (e x))) = e x; simp)
    exact (Nat.card_congr j).symm.trans hfix
  have hrot : Nat.card (Function.fixedPoints (rotation 1)) = 4 := by
    let u (k : Fin 4) : Function.fixedPoints (rotation 1) := ⟨.inl k,rfl⟩
    have hi : Function.Injective u := fun _ _ h => Sum.inl.inj (congrArg Subtype.val h)
    have hs : Function.Surjective u := by
      rintro ⟨k,h⟩
      rcases k with k | ⟨i,b⟩
      · exact ⟨k,rfl⟩
      · change Sum.inr (i,b+1) = (Sum.inr (i,b) : Points) at h
        have hh : b+1=b := congrArg Prod.snd (Sum.inr.inj h)
        exact ((by decide : (1 : ZMod 5) ≠ 0) (add_left_cancel (a := b) (by simpa using hh))).elim
    exact (Nat.card_congr (Equiv.ofBijective u ⟨hi,hs⟩)).symm.trans (Nat.card_fin _)
  have hd' : Fintype.card Points = 144 := Nat.card_eq_fintype_card.symm.trans h144
  have htype := cycle_shape (f c) ((orderOf_injective f.toMonoidHom f.injective _).trans hc) hd' hfix'
  obtain ⟨g,hg⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    (htype.trans (cycle_shape _ rotation_order hd' hrot).symm))
  let e' := e.trans g
  let F := e'.permCongrHom
  have hFc : F c = rotation 1 := hg
  let lift (t : Mover c) : Mover (rotation 1) := by
    refine ⟨⟨F t.val.val,?_,?_⟩,?_⟩
    · rw [← map_pow,t.val.property.1,map_one]
    · intro x h
      apply t.val.property.2 (e'.symm x)
      apply e'.injective
      exact h.trans (e'.apply_symm_apply x).symm
    · have he := (Subgroup.le_normalizer_map F.toMonoidHom (H := zpowers c)) (mem_map_of_mem _ t.property)
      rwa [MonoidHom.map_zpowers,show F.toMonoidHom c = rotation 1 from hFc] at he
  have hl : Function.Injective lift := by
    intro t s he
    apply Subtype.ext
    apply Subtype.ext
    exact F.injective (congrArg (fun v : Mover (rotation 1) => v.val.val) he)
  exact (Nat.card_le_card_of_injective lift hl).trans card_normalizer_matching

end Erdos1160.Order7920

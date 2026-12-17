module

public import Erdos1160.Cancellation
public import Erdos1160.CentralTwoForwardCover
public import Erdos1160.FrattiniQuotientStructure

/-!
# Transfer class counts across an elementary direct factor

An elementary direct factor adds one generator to a finite 2-group
and leaves its Frattini subgroup unchanged.
-/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

private theorem frattini_prod_centralTwo_eq_map {P : Type} [Group P] [Finite P]
    (hprod : IsPGroup 2 (P × CentralTwo)) :
    frattini (P × CentralTwo) = (frattini P).map (MonoidHom.inl P CentralTwo) := by
  let f := MonoidHom.fst P CentralTwo
  let s := MonoidHom.snd P CentralTwo
  have hs : frattini (P × CentralTwo) ≤ s.ker := by
    rw [← exponentTwoLayer_top_eq_frattini hprod]
    exact exponentTwoLayer_top_le_ker s (fun _ _ => mul_comm _ _)
      (fun x => by
        have hcard : Nat.card CentralTwo = 2 := by simp [CentralTwo]
        simpa only [hcard] using (pow_card_eq_one' (x := s x)))
  have hf : Function.Surjective f := fun x => ⟨(x, 1), rfl⟩
  have hm := map_frattini_of_surjective_isPGroup_two hprod f hf
  apply le_antisymm
  · intro x hx
    have hfst : x.1 ∈ frattini P := hm ▸ mem_map_of_mem f hx
    have hsnd : x.2 = 1 := hs hx
    exact ⟨x.1, hfst, Prod.ext rfl hsnd.symm⟩
  · intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := (show y ∈ (frattini (P × CentralTwo)).map f by
      rwa [hm])
    have hzsnd : z.2 = 1 := hs hz
    have h : z = (y, 1) := Prod.ext hzy hzsnd
    show (y, (1 : CentralTwo)) ∈ frattini (P × CentralTwo)
    exact h ▸ hz

/-- The Frattini subgroup is preserved by adding a direct factor of order two. -/
@[no_expose] noncomputable def frattiniProdCentralTwoEquiv {P : Type} [Group P] [Finite P]
    (hprod : IsPGroup 2 (P × CentralTwo)) :
    frattini P ≃* frattini (P × CentralTwo) :=
  ((frattini P).equivMapOfInjective (MonoidHom.inl P CentralTwo)
    (fun _ _ h => congrArg Prod.fst h)).trans
    (MulEquiv.subgroupCongr (frattini_prod_centralTwo_eq_map hprod).symm)

/-- An elementary direct factor adds exactly one generator. -/
theorem rank_prod_centralTwo {P : Type} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (hprod : IsPGroup 2 (P × CentralTwo)) :
    Group.rank (P × CentralTwo) = Group.rank P + 1 := by
  have hη := Nat.card_congr (frattiniProdCentralTwoEquiv hprod).toEquiv
  have hP := (frattini P).card_mul_index
  have hprodP := (frattini (P × CentralTwo)).card_mul_index
  rw [index_eq_card, card_frattini_quotient_two_pow_rank hp] at hP
  rw [index_eq_card, card_frattini_quotient_two_pow_rank hprod, ← hη, Nat.card_prod,
    show Nat.card CentralTwo = 2 by simp [CentralTwo], ← hP, Nat.mul_assoc,
    ← pow_succ] at hprodP
  exact Nat.pow_right_injective (by decide : 1 < 2)
    (Nat.eq_of_mul_eq_mul_left Nat.card_pos hprodP)

/-- A noncentral Frattini subgroup remains noncentral after a direct product
with a group of order two. -/
theorem frattini_noncentral_prod_centralTwo {P : Type} [Group P] [Finite P]
    (hprod : IsPGroup 2 (P × CentralTwo))
    (hn : ¬ frattini P ≤ center P) :
    ¬ frattini (P × CentralTwo) ≤ center (P × CentralTwo) := by
  intro hc
  apply hn
  intro x hx
  have hmem : (x, (1 : CentralTwo)) ∈ frattini (P × CentralTwo) := by
    rw [frattini_prod_centralTwo_eq_map hprod]
    exact mem_map_of_mem (MonoidHom.inl P CentralTwo) hx
  have h := mem_center_iff.mp (hc hmem)
  exact mem_center_iff.mpr fun y => congrArg Prod.fst (h (y, 1))

/-- Adding a direct factor of order two embeds any covered family of
isomorphism classes into the larger order. -/
theorem gWith_le_of_prod_centralTwo_cover {P Q : FiniteGrp.{0} → Prop} (n : ℕ)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G →
      Q (FiniteGrp.of (G × CentralTwo))) :
    gWith P n ≤ gWith Q (2 * n) := by
  classical
  let X := classesWith P n
  let Y := classesWith Q (2 * n)
  let : Finite X := (classesWith_finite _ _).to_subtype
  let : Finite Y := (classesWith_finite _ _).to_subtype
  have hrep (x : X) : ∃ G : FiniteGrp.{0}, Nat.card G = n ∧ P G ∧ cls G = x.val := by
    obtain ⟨G, ⟨hG, hp⟩, hcls⟩ := x.property
    exact ⟨G, hG, hp, hcls⟩
  let G (x : X) := (hrep x).choose
  let F (x : X) := FiniteGrp.of (G x × CentralTwo)
  have hF (x : X) : Nat.card (F x) = 2 * n := by
    change Nat.card (G x × CentralTwo) = 2 * n
    rw [Nat.card_prod, (hrep x).choose_spec.1,
      show Nat.card CentralTwo = 2 by simp [CentralTwo], Nat.mul_comm]
  let enc (x : X) : Y :=
    ⟨cls (F x), ⟨F x, ⟨hF x, hcover (G x) (hrep x).choose_spec.1 (hrep x).choose_spec.2.1⟩, rfl⟩⟩
  have hinj : Function.Injective enc := by
    intro x y h
    have he : Nonempty (G x × CentralTwo ≃* G y × CentralTwo) :=
      (cls_eq_iff (F x) (F y)).1 (congrArg Subtype.val h)
    have hs := directFactorCancellation (G x) (G y) he
    exact Subtype.ext ((hrep x).choose_spec.2.2.symm.trans
      (((cls_eq_iff (G x) (G y)).2 hs).trans (hrep y).choose_spec.2.2))
  exact Nat.card_le_card_of_injective enc hinj

end Erdos1160

/-- info: 'Erdos1160.gWith_le_of_prod_centralTwo_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_le_of_prod_centralTwo_cover

module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index

/-! # Nonabelian simple sections of extensions -/

@[expose] public section

namespace Erdos1160

/-- A group section is a quotient of a subgroup. -/
def IsGroupSection (S G : Type*) [Group S] [Group G] : Prop :=
  ∃ (H : Subgroup G) (f : H →* S), Function.Surjective f

namespace IsGroupSection

variable {S A B : Type*} [Group S] [Group A] [Group B]

theorem card_dvd (h : IsGroupSection S A) : Nat.card S ∣ Nat.card A := by
  obtain ⟨H,f,hf⟩ := h
  exact (Subgroup.card_dvd_of_surjective hf).trans H.card_subgroup_dvd_card

theorem of_surjective (f : A →* B) (hf : Function.Surjective f)
    (h : IsGroupSection S B) : IsGroupSection S A := by
  obtain ⟨H,g,hg⟩ := h
  exact ⟨H.comap f,g.comp (f.subgroupComap H),hg.comp (f.subgroupComap_surjective H hf)⟩

theorem isSolvable [Group.IsSolvable A] (h : IsGroupSection S A) : Group.IsSolvable S := by
  obtain ⟨H,f,hf⟩ := h
  exact Group.isSolvable_of_surjective hf

/-- A simple section lies in the kernel or in the target of any homomorphism.
The subgroup presenting the section can meet the kernel nontrivially. -/
theorem ker_or_target [IsSimpleGroup S] (φ : A →* B) (h : IsGroupSection S A) :
    IsGroupSection S φ.ker ∨ IsGroupSection S B := by
  classical
  obtain ⟨H,f,hf⟩ := h
  let u := φ.comp H.subtype
  let q := u.rangeRestrict
  let : (q.ker.map f).Normal := (inferInstance : q.ker.Normal).map f hf
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (q.ker.map f) with hbot | htop
  · right
    have hq : q.ker ≤ f.ker := (Subgroup.map_eq_bot_iff _).mp hbot
    let g := q.liftOfSurjective u.rangeRestrict_surjective ⟨f,hq⟩
    refine ⟨u.range,g,?_⟩
    intro y
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨q x,q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv u.rangeRestrict_surjective) ⟨f,hq⟩ x⟩
  · left
    let j : q.ker →* φ.ker := (H.subtype.comp q.ker.subtype).codRestrict φ.ker
      (fun x => congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))
    have hj : Function.Injective j := by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : φ.ker => (z : A)) h
    let e := (MonoidHom.ofInjective hj).symm
    have hs : Function.Surjective (f.comp q.ker.subtype) := by
      intro y
      obtain ⟨x,hx,he⟩ := (show y ∈ q.ker.map f from htop ▸ Subgroup.mem_top y)
      exact ⟨⟨x,hx⟩,he⟩
    exact ⟨j.range,(f.comp q.ker.subtype).comp e.toMonoidHom,hs.comp e.surjective⟩

end IsGroupSection

/-- Every nonsolvable simple section has order at most the specified bound. -/
def HasBoundedSimpleSections (b : ℕ) (A : Type*) [Group A] : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ Group.IsSolvable S →
    IsGroupSection S A → Nat.card S ≤ b

theorem hasBoundedSimpleSections_of_solvable (b : ℕ) (A : Type*) [Group A] [Group.IsSolvable A] :
    HasBoundedSimpleSections b A := by
  intro S _ _ _ hn h
  exact (hn h.isSolvable).elim

theorem hasBoundedSimpleSections_of_card_le {b : ℕ} (A : Type*) [Group A] [Finite A]
    (hc : Nat.card A ≤ b) : HasBoundedSimpleSections b A := by
  intro S _ _ _ _ h
  exact (Nat.le_of_dvd Nat.card_pos h.card_dvd).trans hc

theorem hasBoundedSimpleSections_of_extension {b : ℕ} {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hk : HasBoundedSimpleSections b f.ker) (hb : HasBoundedSimpleSections b B) :
    HasBoundedSimpleSections b A := by
  intro S _ _ _ hn h
  exact (h.ker_or_target f).elim (hk S hn) (hb S hn)

theorem hasBoundedSimpleSections_of_injective {b : ℕ} {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) (hb : HasBoundedSimpleSections b B) :
    HasBoundedSimpleSections b A := by
  apply hasBoundedSimpleSections_of_extension f _ hb
  rw [(MonoidHom.ker_eq_bot_iff f).mpr hf]
  exact hasBoundedSimpleSections_of_solvable _ _

/-- A bound on the simple sections of each coordinate holds for the whole finite product. -/
theorem hasBoundedSimpleSections_finPi (b k : ℕ) :
    ∀ (T : Fin k → Type) [∀ i, Group (T i)], (∀ i, HasBoundedSimpleSections b (T i)) →
      HasBoundedSimpleSections b (∀ i, T i) := by
  induction k with
  | zero =>
    intro T _ _
    exact hasBoundedSimpleSections_of_solvable _ _
  | succ k ih =>
    intro T _ h
    let f := Pi.evalMonoidHom T 0
    let j : f.ker →* (∀ i : Fin k, T i.succ) :=
      { toFun := fun x i => x.val i.succ
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hj : Function.Injective j := by
      intro x y hxy
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun l => ?_) i
      · exact (MonoidHom.mem_ker.mp x.property).trans (MonoidHom.mem_ker.mp y.property).symm
      · exact congrFun hxy l
    exact hasBoundedSimpleSections_of_extension f
      (hasBoundedSimpleSections_of_injective j hj (ih (fun i => T i.succ) (fun i => h i.succ))) (h 0)

/-- A solvable kernel and any finite number of small coordinates suffice. -/
theorem hasBoundedSimpleSections_of_solvable_kernel_to_small_product {b k : ℕ}
    {A : Type} [Group A] (T : Fin k → Type) [∀ i, Group (T i)] [∀ i, Finite (T i)]
    (f : A →* ∀ i, T i) [Group.IsSolvable f.ker] (hT : ∀ i, Nat.card (T i) ≤ b) :
    HasBoundedSimpleSections b A :=
  hasBoundedSimpleSections_of_extension f (hasBoundedSimpleSections_of_solvable _ _)
    (hasBoundedSimpleSections_finPi b k T (fun i => hasBoundedSimpleSections_of_card_le _ (hT i)))

end Erdos1160

/-- info: 'Erdos1160.hasBoundedSimpleSections_of_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hasBoundedSimpleSections_of_extension

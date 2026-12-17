module

public import Erdos1160.Definitions
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Solvable

/-!
# Isomorphism classes of finite groups

Two objects of `FiniteGrp.{0}` have the same class exactly when they are
isomorphic as groups. For each order the classes form a finite set, since
every group of order `n` is isomorphic to a group structure on `Fin n` and a
group structure is determined by its multiplication table.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The isomorphism class of a finite group. -/
abbrev cls (G : FiniteGrp.{0}) : Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.mk _ G

/-- The classes of groups of order `n` that satisfy `P`. -/
abbrev classesWith (P : FiniteGrp.{0} → Prop) (n : ℕ) :
    Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  cls '' {G : FiniteGrp.{0} | Nat.card G = n ∧ P G}

/-- Two finite groups have the same class exactly when they are isomorphic. -/
theorem cls_eq_iff (G H : FiniteGrp.{0}) : cls G = cls H ↔ Nonempty (G ≃* H) := by
  constructor
  · intro h
    obtain ⟨f⟩ := Quotient.exact h
    exact ⟨((inducedFunctor FiniteGrp.toGrp).mapIso f).groupIsoToMulEquiv⟩
  · rintro ⟨e⟩
    exact Quotient.sound ⟨InducedCategory.isoMk e.toGrpIso⟩

/-- The classes of groups of order `n` form a finite set. -/
theorem classes_finite (n : ℕ) :
    (cls '' {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  have hfin : Finite (Group (Fin n)) :=
    Finite.of_injective
      (fun i : Group (Fin n) => @HMul.hMul (Fin n) (Fin n) (Fin n) (@instHMul _ i.toMul))
      (fun _ _ h => Group.ext h)
  refine (Set.finite_range (fun i : Group (Fin n) => cls (@FiniteGrp.of (Fin n) i _))).subset ?_
  rintro _ ⟨G, hG, rfl⟩
  let e : G ≃ Fin n := (Finite.equivFin G).trans (finCongr hG)
  let inst : Group (Fin n) := e.symm.group
  refine ⟨inst, ?_⟩
  rw [cls_eq_iff]
  exact ⟨e.symm.mulEquiv⟩

theorem classesWith_finite (P : FiniteGrp.{0} → Prop) (n : ℕ) : (classesWith P n).Finite :=
  (classes_finite n).subset (Set.image_mono fun _ hG => hG.1)

/-- Every positive order has a group, namely the cyclic group. -/
theorem one_le_g {n : ℕ} (hn : 0 < n) : 1 ≤ g n := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite (Multiplicative (ZMod n)) := inferInstanceAs (Finite (ZMod n))
  rw [Nat.one_le_iff_ne_zero, g, Ne, Set.ncard_eq_zero (classes_finite n)]
  refine Set.Nonempty.ne_empty ⟨_, FiniteGrp.of (Multiplicative (ZMod n)), ?_, rfl⟩
  show Nat.card (Multiplicative (ZMod n)) = n
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- For a property `P` preserved by isomorphisms, the classes with and without `P` partition
all classes of each order. -/
theorem g_eq_gWith_add_gWith (P : FiniteGrp.{0} → Prop)
    (hP : ∀ G H : FiniteGrp.{0}, Nonempty (G ≃* H) → P G → P H) (n : ℕ) :
    g n = gWith P n + gWith (fun G => ¬ P G) n := by
  have hunion : {G : FiniteGrp.{0} | Nat.card G = n} =
      {G : FiniteGrp.{0} | Nat.card G = n ∧ P G} ∪
        {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ P G} := by
    ext G
    by_cases h : P G <;> simp [h]
  rw [g, gWith, gWith, hunion, Set.image_union]
  refine Set.ncard_union_eq ?_ (classesWith_finite _ n) (classesWith_finite _ n)
  rw [Set.disjoint_left]
  rintro _ ⟨G, ⟨-, hG⟩, rfl⟩ ⟨H, ⟨-, hH⟩, hGH⟩
  exact hH (hP G H ((cls_eq_iff G H).1 hGH.symm) hG)

/-- The solvable and nonsolvable classes of each order partition all classes. -/
theorem g_eq_solvable_add_nonsolvable (n : ℕ) :
    g n = gWith (fun G => Group.IsSolvable G) n + gWith (fun G => ¬ Group.IsSolvable G) n :=
  g_eq_gWith_add_gWith _ (fun _ _ ⟨e⟩ hG => by
    have := hG
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective) n

end Erdos1160

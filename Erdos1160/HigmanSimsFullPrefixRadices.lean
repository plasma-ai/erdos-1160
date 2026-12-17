module

public import Erdos1160.HigmanSimsCoreGeneration
public import Erdos1160.HigmanSimsStoredChartWeightAttachment

/-!
# Relative indices in a flattened chart of actual weight marks
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G A B Q : Type*} [Group G] [Group A] [Group B] [Group Q]

private theorem simsFullPrefix_map {n : ℕ} (q : A →* Q) (x : Fin n → A) (i : ℕ) :
    (generatorPrefix x i).map q = generatorPrefix (q ∘ x) i := by
  rw [generatorPrefix, MonoidHom.map_closure, Set.image_image]
  rfl

/-- A marked isomorphism preserves the exact actual index of every prefix step. -/
theorem simsGeneratorPrefix_relIndex_equiv {n : ℕ} (e : A ≃* B) (x : Fin n → A) (i : Fin n) :
    (generatorPrefix (e ∘ x) i.val).relIndex (generatorPrefix (e ∘ x) (i.val + 1)) =
      (generatorPrefix x i.val).relIndex (generatorPrefix x (i.val + 1)) := by
  change (generatorPrefix (e.toMonoidHom ∘ x) i.val).relIndex
    (generatorPrefix (e.toMonoidHom ∘ x) (i.val + 1)) = _
  rw [← simsFullPrefix_map, ← simsFullPrefix_map]
  exact Subgroup.relIndex_map_map_of_injective _ _ e.injective

/-- The ordinary weight factor presented as a quotient inside its weight subgroup. -/
abbrev SimsWeightFactor (G : Type*) [Group G] (j : ℕ) :=
  (simsWeightSubgroup G j) ⧸ (simsWeightSubgroup G (j + 1)).subgroupOf (simsWeightSubgroup G j)

/-- The quotient inside the weight subgroup and its ambient quotient image
have the same actual marked representatives. -/
noncomputable def simsWeightFactorEquivStrip (G : Type*) [Group G] (j : ℕ) :
    SimsWeightFactor G j ≃* simsWeightStrip G j (j + 1) :=
  (QuotientGroup.quotientMulEquivOfEq (simsWeightStripMap_ker G j (j + 1)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (simsWeightStripMap G j (j + 1))
      (simsWeightStripMap_surjective G j (j + 1)))

theorem simsWeightFactorEquivStrip_apply_mk (G : Type*) [Group G] (j : ℕ)
    (a : simsWeightSubgroup G j) :
    simsWeightFactorEquivStrip G j (QuotientGroup.mk' _ a) = simsWeightStripMap G j (j + 1) a := rfl

/-- A global prefix projected modulo the next weight consists exactly of
its earlier labels in the current layer. The extra projected marks are identities. -/
private theorem simsMappedPrefix_eq_local {n m : ℕ} (q : A →* Q) (f : B →* Q)
    (x : Fin n → A) (y : Fin m → B) (weight : Fin n → ℕ) (j : ℕ)
    (ι : Fin m → Fin n) (c d : ℕ)
    (hrange : ∀ a, weight a = j → ∃ p, ι p = a)
    (hproj : ∀ p, q (x (ι p)) = f (y p))
    (hbefore : ∀ p, (ι p).val < c ↔ p.val < d)
    (hkill : ∀ a, a.val < c → weight a ≠ j → q (x a) = 1) :
    (generatorPrefix x c).map q = (generatorPrefix y d).map f := by
  rw [simsFullPrefix_map, simsFullPrefix_map]
  apply le_antisymm <;> rw [generatorPrefix, closure_le]
  · rintro _ ⟨a, ha, rfl⟩
    by_cases hw : weight a = j
    · obtain ⟨p, rfl⟩ := hrange a hw
      have h := mem_generatorPrefix (f ∘ y) p ((hbefore p).mp ha)
      change f (y p) ∈ generatorPrefix (f ∘ y) d at h
      rwa [← hproj p] at h
    · have ha' : (q ∘ x) a = 1 := hkill a ha hw
      rw [ha']
      exact one_mem _
  · rintro _ ⟨p, hp, rfl⟩
    have h := mem_generatorPrefix (q ∘ x) (ι p) ((hbefore p).mpr hp)
    change q (x (ι p)) ∈ generatorPrefix (q ∘ x) c at h
    rwa [hproj p] at h

/-- Every exact-weight layer cover supplies the kernel inside the full chart.
The index of a full step therefore agrees with the same sorted layer step. -/
theorem simsFullPrefix_relIndex_eq_layer [Group.IsNilpotent G] {n m k j : ℕ}
    (weight : Fin n → ℕ) (horder : Antitone weight) (hweight : ∀ a, k ≤ weight a)
    (x : Fin n → simsWeightSubgroup G k) (hx : ∀ a, (x a : G) ∈ simsWeightSubgroup G (weight a))
    (hgen : ∀ d, k ≤ d → simsWeightSubgroup G d ≤
      closure ((fun a => (x a : G)) '' {a | weight a = d}) ⊔ simsWeightSubgroup G (d + 1))
    (ι : Fin m ↪o Fin n) (hw : ∀ p, weight (ι p) = j)
    (hrange : ∀ a, weight a = j → ∃ p, ι p = a)
    (y : Fin m → simsWeightStrip G j (j + 1))
    (hy : ∀ p, (y p : G ⧸ simsWeightSubgroup G (j + 1)) = simsWeightProjection G (j + 1) (x (ι p) : G))
    (p : Fin m) :
    (generatorPrefix x (ι p).val).relIndex (generatorPrefix x ((ι p).val + 1)) =
      (generatorPrefix y p.val).relIndex (generatorPrefix y (p.val + 1)) := by
  let q := (simsWeightProjection G (j + 1)).comp (simsWeightSubgroup G k).subtype
  let f := (simsWeightStrip G j (j + 1)).subtype
  have hjk : k ≤ j := hw p ▸ hweight (ι p)
  have hq : q.ker = (simsWeightSubgroup G (j + 1)).comap (simsWeightSubgroup G k).subtype := by
    change (QuotientGroup.mk' (simsWeightSubgroup G (j + 1))).ker.comap
      (simsWeightSubgroup G k).subtype = _
    rw [QuotientGroup.ker_mk']
  have hker : q.ker ≤ generatorPrefix x (ι p).val := by
    rw [hq, ← simsWeightedMarks_generate_kernel_in_strip (hjk.trans (Nat.le_succ j))
      (Nat.zero_lt_succ j) x weight hx (fun d hd => hgen d ((hjk.trans (Nat.le_succ j)).trans hd))]
    apply closure_mono
    apply Set.image_mono
    intro a ha
    change a.val < (ι p).val
    by_contra hn
    have hle : ι p ≤ a := Nat.le_of_not_gt hn
    have hwa : weight a ≤ j := (horder hle).trans_eq (hw p)
    exact Nat.not_succ_le_self j (ha.trans hwa)
  have hker' : q.ker ≤ generatorPrefix x ((ι p).val + 1) :=
    hker.trans (generatorPrefix_mono x (Nat.le_succ _))
  have hproj (a : Fin m) : q (x (ι a)) = f (y a) := (hy a).symm
  have hkill (a : Fin n) (ha : a.val < (ι p).val + 1) (hne : weight a ≠ j) : q (x a) = 1 := by
    have hale : a ≤ ι p := Nat.le_of_lt_succ ha
    have hja : j ≤ weight a := (hw p).symm ▸ horder hale
    have hja' : j + 1 ≤ weight a := Nat.succ_le_of_lt (lt_of_le_of_ne hja (Ne.symm hne))
    apply MonoidHom.mem_ker.mp
    rw [hq]
    exact simsWeightSubgroup_antitone hja' (hx a)
  have hprev : (generatorPrefix x (ι p).val).map q = (generatorPrefix y p.val).map f :=
    simsMappedPrefix_eq_local q f x y weight j ι _ _ hrange hproj
      (fun _ => ι.lt_iff_lt) (fun a ha => hkill a (ha.trans (Nat.lt_succ_self _)))
  have hnext : (generatorPrefix x ((ι p).val + 1)).map q = (generatorPrefix y (p.val + 1)).map f :=
    simsMappedPrefix_eq_local q f x y weight j ι _ _ hrange hproj
      (fun _ => Nat.lt_succ_iff.trans (ι.le_iff_le.trans Nat.lt_succ_iff.symm)) hkill
  have hidx : ((generatorPrefix x (ι p).val).map q).relIndex
      ((generatorPrefix x ((ι p).val + 1)).map q) =
      (generatorPrefix x (ι p).val).relIndex (generatorPrefix x ((ι p).val + 1)) := by
    rw [Subgroup.relIndex_map_map, sup_eq_left.mpr hker, sup_eq_left.mpr hker']
  rw [← hidx, hprev, hnext]
  exact Subgroup.relIndex_map_map_of_injective _ _ (simsWeightStrip G j (j + 1)).subtype_injective

/-- The global marks of one weight cover that layer when their images
in its actual factor generate it. -/
theorem simsWeightLayer_lifts_cover {I : Type*} {j : ℕ} (x : I → simsWeightSubgroup G j)
    (hx : closure (Set.range (simsWeightStripMap G j (j + 1) ∘ x)) = ⊤) :
    simsWeightSubgroup G j ≤
      closure (Set.range fun a => (x a : G)) ⊔ simsWeightSubgroup G (j + 1) := by
  let A := simsWeightSubgroup G j
  let D := simsWeightSubgroup G (j + 1)
  let q := simsWeightStripMap G j (j + 1)
  have hmap : (closure (Set.range x)).map q = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact hx
  have htop : closure (Set.range x) ⊔ q.ker = ⊤ := by
    rw [← Subgroup.comap_map_eq, hmap, Subgroup.comap_top]
  have h := congrArg (Subgroup.map A.subtype) htop
  rw [Subgroup.map_sup, MonoidHom.map_closure, ← Set.range_comp, simsWeightStripMap_ker,
    Subgroup.comap_subtype, map_subgroupOf_eq_of_le (simsWeightSubgroup_antitone (Nat.le_succ j)),
    Subgroup.map_top, Subgroup.range_subtype] at h
  exact h.ge

end Erdos1160.Higman

module

public import Erdos1160.HigmanSimsFrattiniLift
public import Erdos1160.HigmanSimsWeightedCommutator

meta import Lean.Elab.Tactic.Omega

/-!
# Lower central generation by the fixed core
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

private theorem simsTripleCommutator_le_mod_normal (A B C N : Subgroup G) [N.Normal]
    (h₀ : ⁅⁅B, C⁆, A⁆ ≤ N) (h₁ : ⁅⁅C, A⁆, B⁆ ≤ N) : ⁅⁅A, B⁆, C⁆ ≤ N := by
  rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff] at h₀ h₁ ⊢
  simp only [Subgroup.map_commutator] at h₀ h₁ ⊢
  exact commutator_commutator_eq_bot_of_rotate h₀ h₁

private theorem simsSupCommutator_le_mod_normal (A B C N : Subgroup G) [N.Normal]
    (hA : ⁅A, C⁆ ≤ N) (hB : ⁅B, C⁆ ≤ N) : ⁅A ⊔ B, C⁆ ≤ N := by
  rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator,
    commutator_eq_bot_iff_le_centralizer] at hA hB ⊢
  rw [Subgroup.map_sup]
  exact sup_le hA hB

private theorem simsNormal_of_lowerCentral_between (N : Subgroup G) (n : ℕ)
    (h₀ : (⊤ : Subgroup G).lowerCentralSeries (n + 1) ≤ N)
    (h₁ : N ≤ (⊤ : Subgroup G).lowerCentralSeries n) : N.Normal := by
  apply commutator_top_right_le_iff.mp
  exact (commutator_mono_left h₁).trans h₀

private theorem simsLowerCentralSeries_subgroup_commutator_le (C : Subgroup G) (a b : ℕ) :
    ⁅C.lowerCentralSeries a, C.lowerCentralSeries b⁆ ≤ C.lowerCentralSeries (a + b + 1) := by
  have h := Subgroup.map_mono (f := C.subtype) (simsLowerCentralSeries_commutator_le (G := C) a b)
  simpa only [Subgroup.map_commutator, Subgroup.top_subtype_lowerCentralSeries] using h

/-- The action of the ambient group on the successive core terms is generated
by the next core term modulo one more ambient weight. -/
theorem simsCore_lowerCentralSeries_commutator_le (C : Subgroup G)
    (h₂ : (⊤ : Subgroup G).lowerCentralSeries 1 ≤
      C.lowerCentralSeries 1 ⊔ (⊤ : Subgroup G).lowerCentralSeries 2) (n : ℕ) :
    ⁅C.lowerCentralSeries n, (⊤ : Subgroup G)⁆ ≤
      C.lowerCentralSeries (n + 1) ⊔ (⊤ : Subgroup G).lowerCentralSeries (n + 2) := by
  let T := (⊤ : Subgroup G).lowerCentralSeries
  let K := C.lowerCentralSeries
  have hCG : ⁅C, (⊤ : Subgroup G)⁆ ≤ K 1 ⊔ T 2 :=
    (commutator_mono_left (le_top : C ≤ ⊤)).trans h₂
  induction n with
  | zero => exact hCG
  | succ n ih =>
    let D := K (n + 2) ⊔ T (n + 3)
    have hD : D ≤ T (n + 2) := sup_le (lowerCentralSeries_mono _ le_top)
      ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ _))
    let : D.Normal := simsNormal_of_lowerCentral_between D (n + 2) le_sup_right hD
    change ⁅⁅K n, C⁆, (⊤ : Subgroup G)⁆ ≤ D
    apply simsTripleCommutator_le_mod_normal
    · refine (commutator_mono_left hCG).trans ?_
      apply simsSupCommutator_le_mod_normal
      · apply le_trans _ (le_sup_left : K (n + 2) ≤ D)
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          simsLowerCentralSeries_subgroup_commutator_le C 1 n
      · calc
          ⁅T 2, K n⁆ ≤ ⁅T 2, T n⁆ := commutator_mono_right (lowerCentralSeries_mono _ le_top)
          _ ≤ T (n + 3) := by
            simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
              simsLowerCentralSeries_commutator_le (G := G) 2 n
          _ ≤ D := le_sup_right
    · rw [commutator_comm (⊤ : Subgroup G) (K n)]
      refine (commutator_mono_left ih).trans ?_
      apply simsSupCommutator_le_mod_normal
      · exact (le_sup_left : K (n + 2) ≤ D)
      · exact (commutator_mono_right (le_top : C ≤ ⊤)).trans (le_sup_right : T (n + 3) ≤ D)

/-- If the core generates the second layer, it generates every subsequent
lower central layer modulo the next ambient term. -/
theorem simsCore_lowerCentralSeries_le_sup (C : Subgroup G)
    (h₂ : (⊤ : Subgroup G).lowerCentralSeries 1 ≤
      C.lowerCentralSeries 1 ⊔ (⊤ : Subgroup G).lowerCentralSeries 2) (n : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries (n + 1) ≤
      C.lowerCentralSeries (n + 1) ⊔ (⊤ : Subgroup G).lowerCentralSeries (n + 2) := by
  let T := (⊤ : Subgroup G).lowerCentralSeries
  let K := C.lowerCentralSeries
  induction n with
  | zero => exact h₂
  | succ n ih =>
    change ⁅T (n + 1), (⊤ : Subgroup G)⁆ ≤ K (n + 2) ⊔ T (n + 3)
    refine (commutator_mono_left ih).trans ?_
    rw [commutator_sup_right]
    exact sup_le (simsCore_lowerCentralSeries_commutator_le C h₂ (n + 1))
      (le_sup_right : T (n + 3) ≤ K (n + 2) ⊔ T (n + 3))

private theorem simsLowerCentralSeries_le_of_steps [Group.IsNilpotent G] (M : Subgroup G)
    (n : ℕ) (hstep : ∀ d, n ≤ d → (⊤ : Subgroup G).lowerCentralSeries d ≤
      M ⊔ (⊤ : Subgroup G).lowerCentralSeries (d + 1)) :
    (⊤ : Subgroup G).lowerCentralSeries n ≤ M := by
  let T := (⊤ : Subgroup G).lowerCentralSeries
  have hcollapse : ∀ extra d, n ≤ d → T (d + extra) = ⊥ → T d ≤ M := by
    intro extra
    induction extra with
    | zero =>
      intro d _ hd
      change T d = ⊥ at hd
      rw [hd]
      exact bot_le
    | succ extra ih =>
      intro d hnd hd
      have hnext : T (d + 1 + extra) = ⊥ := by
        have ha : d + 1 + extra = d + (extra + 1) := by omega
        rwa [ha]
      exact (hstep d hnd).trans
        (sup_le le_rfl (ih (d + 1) (hnd.trans (Nat.le_succ d)) hnext))
  obtain ⟨N, hN⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := G)).mp inferInstance
  have hbot : T (n + N) = ⊥ := by
    apply le_bot_iff.mp
    rw [← hN]
    exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
  exact hcollapse N n le_rfl hbot

/-- In a nilpotent group, a core generating the second layer has exactly the
same lower central subgroups in every degree at least two. -/
theorem simsCore_lowerCentralSeries_eq [Group.IsNilpotent G] (C : Subgroup G)
    (h₂ : (⊤ : Subgroup G).lowerCentralSeries 1 ≤
      C.lowerCentralSeries 1 ⊔ (⊤ : Subgroup G).lowerCentralSeries 2) (n : ℕ) :
    C.lowerCentralSeries (n + 1) = (⊤ : Subgroup G).lowerCentralSeries (n + 1) := by
  refine le_antisymm (lowerCentralSeries_mono _ le_top) (simsLowerCentralSeries_le_of_steps _ _ ?_)
  intro d hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact (simsCore_lowerCentralSeries_le_sup C h₂ k).trans
    (sup_le_sup_right (C.lowerCentralSeries_antitone hd) _)

/-- Layer generation by actual weighted marks gives generation of the whole
kernel at any cut. The marks may be chosen separately in each layer. -/
theorem simsWeightedMarks_generate_kernel [Group.IsNilpotent G] {I : Type*}
    (x : I → G) (weight : I → ℕ) (cut : ℕ) (hc : 0 < cut)
    (hw : ∀ a, x a ∈ simsWeightSubgroup G (weight a))
    (hgen : ∀ d, cut ≤ d → simsWeightSubgroup G d ≤
      closure (x '' {a | weight a = d}) ⊔ simsWeightSubgroup G (d + 1)) :
    closure (x '' {a | cut ≤ weight a}) = simsWeightSubgroup G cut := by
  let M := closure (x '' {a | cut ≤ weight a})
  apply le_antisymm
  · rw [closure_le]
    rintro _ ⟨a, ha, rfl⟩
    exact simsWeightSubgroup_antitone ha (hw a)
  · change (⊤ : Subgroup G).lowerCentralSeries (cut - 1) ≤ M
    apply simsLowerCentralSeries_le_of_steps
    intro d hd
    have hd' : cut ≤ d + 1 := by omega
    have h : closure (x '' {a | weight a = d + 1}) ≤ M := by
      apply closure_mono
      rintro _ ⟨a, ha, rfl⟩
      change weight a = d + 1 at ha
      exact ⟨a, show cut ≤ weight a by simpa only [ha] using hd', rfl⟩
    exact (hgen (d + 1) hd').trans (sup_le_sup_right h _)

/-- Kernel generation in the actual weight subgroup, in the form needed
by the marked quotient attachment. -/
theorem simsWeightedMarks_generate_kernel_in_strip [Group.IsNilpotent G] {I : Type*}
    {k cut : ℕ} (hkc : k ≤ cut) (hc : 0 < cut)
    (x : I → simsWeightSubgroup G k) (weight : I → ℕ)
    (hw : ∀ a, (x a : G) ∈ simsWeightSubgroup G (weight a))
    (hgen : ∀ d, cut ≤ d → simsWeightSubgroup G d ≤
      closure ((fun a => (x a : G)) '' {a | weight a = d}) ⊔ simsWeightSubgroup G (d + 1)) :
    closure (x '' {a | cut ≤ weight a}) =
      (simsWeightSubgroup G cut).comap (simsWeightSubgroup G k).subtype := by
  apply Subgroup.map_injective (simsWeightSubgroup G k).subtype_injective
  rw [MonoidHom.map_closure, Set.image_image, Subgroup.map_comap_eq, Subgroup.range_subtype,
    inf_eq_right.mpr (simsWeightSubgroup_antitone hkc)]
  exact simsWeightedMarks_generate_kernel (fun a => (x a : G)) weight cut hc hw hgen

/-- The actual leading basis gives the degree-two hypothesis for the core
subgroup containing the two inputs of each defining commutator. -/
theorem simsCore_second_layer_le_sup_of_definingBasis {I : Type*} [Finite G]
    (hG : IsPGroup 2 G) (C : Subgroup G) (u v : I → G)
    (hu : ∀ i, u i ∈ C) (hv : ∀ i, v i ∈ C)
    (B : Module.Basis I (ZMod 2) (OrdinaryLeadingSpace G))
    (hB : ∀ i, B i = ordinaryCommutatorClass (u i) (v i)) :
    (⊤ : Subgroup G).lowerCentralSeries 1 ≤
      C.lowerCentralSeries 1 ⊔ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  let D := commutator G
  let N := (⊤ : Subgroup G).lowerCentralSeries 2
  let q := QuotientGroup.mk' (N.subgroupOf D)
  let K := (C.lowerCentralSeries 1).subgroupOf D
  have hgen : K.map q = ⊤ := by
    apply top_unique
    rw [← ordinarySimsDefiningBasis_generates hG u v B hB, closure_le]
    rintro z ⟨i, rfl⟩
    exact mem_map_of_mem q (show (⟨⁅u i, v i⁆,
      commutator_mem_commutator (mem_top _) (mem_top _)⟩ : D) ∈ K from
      commutator_mem_commutator (hu i) (hv i))
  intro g hg
  let a : D := ⟨g, by simpa only [D, ← top_lowerCentralSeries_one] using hg⟩
  have hqa : q a ∈ K.map q := hgen.symm ▸ mem_top _
  obtain ⟨b, hb, hba⟩ := mem_map.mp hqa
  have hdiff : b⁻¹ * a ∈ N.subgroupOf D := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (b⁻¹ * a) = 1
    rw [map_mul, map_inv, hba, inv_mul_cancel]
  have hb' : (b : G) ∈ C.lowerCentralSeries 1 ⊔ N :=
    (show C.lowerCentralSeries 1 ≤ C.lowerCentralSeries 1 ⊔ N from le_sup_left) hb
  have hd' : (b : G)⁻¹ * g ∈ C.lowerCentralSeries 1 ⊔ N :=
    (show N ≤ C.lowerCentralSeries 1 ⊔ N from le_sup_right) hdiff
  simpa only [mul_inv_cancel_left] using (C.lowerCentralSeries 1 ⊔ N).mul_mem hb' hd'

/-- In a finite binary group, the actual defining basis suffices to identify
all lower central terms of the ambient group and the core. -/
theorem simsCore_lowerCentralSeries_eq_of_definingBasis {I : Type*} [Finite G]
    (hG : IsPGroup 2 G) (C : Subgroup G) (u v : I → G)
    (hu : ∀ i, u i ∈ C) (hv : ∀ i, v i ∈ C)
    (B : Module.Basis I (ZMod 2) (OrdinaryLeadingSpace G))
    (hB : ∀ i, B i = ordinaryCommutatorClass (u i) (v i)) (n : ℕ) :
    C.lowerCentralSeries (n + 1) = (⊤ : Subgroup G).lowerCentralSeries (n + 1) := by
  let : Group.IsNilpotent G := hG.isNilpotent
  exact simsCore_lowerCentralSeries_eq C (simsCore_second_layer_le_sup_of_definingBasis hG C u v hu hv B hB) n

/-- Iterated left-normed commutators of the actual core marks. Index zero
is the list of marks itself. -/
def simsCoreCommutatorWords (s : Set G) : ℕ → Set G
  | 0 => s
  | n + 1 => {z | ∃ x ∈ simsCoreCommutatorWords s n, ∃ y ∈ s, ⁅x, y⁆ = z}

private theorem simsCoreCommutatorWords_subset (s : Set G) (n : ℕ) :
    simsCoreCommutatorWords s n ⊆ ((closure s).lowerCentralSeries n : Set G) := by
  induction n with
  | zero => exact subset_closure
  | succ n ih =>
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact commutator_mem_commutator (ih hx) (subset_closure hy)

/-- The left-normed commutator words generate the same layer as the full
lower central subgroup of the core. -/
theorem simsCoreCommutatorWords_sup (s : Set G) (n : ℕ) :
    closure (simsCoreCommutatorWords s n) ⊔ (⊤ : Subgroup G).lowerCentralSeries (n + 1) =
      (closure s).lowerCentralSeries n ⊔ (⊤ : Subgroup G).lowerCentralSeries (n + 1) := by
  let T := (⊤ : Subgroup G).lowerCentralSeries
  let C := closure s
  let K := C.lowerCentralSeries
  induction n with
  | zero => rfl
  | succ n ih =>
    let D := closure (simsCoreCommutatorWords s (n + 1)) ⊔ T (n + 2)
    have hW (d : ℕ) : closure (simsCoreCommutatorWords s d) ≤ K d := by
      rw [closure_le]
      exact simsCoreCommutatorWords_subset s d
    have hD : D ≤ T (n + 1) := sup_le
      ((hW _).trans (lowerCentralSeries_mono _ le_top))
      ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ _))
    let : D.Normal := simsNormal_of_lowerCentral_between D (n + 1) le_sup_right hD
    have hgen : ⁅closure (simsCoreCommutatorWords s n), C⁆ ≤ D := by
      apply simsCommutator_closure_le_of_normalizer D (simsCoreCommutatorWords s n) s
      · rw [normalizer_eq_top]
        exact fun _ _ => mem_top _
      · rw [normalizer_eq_top]
        exact fun _ _ => mem_top _
      · intro x hx y hy
        exact (show closure (simsCoreCommutatorWords s (n + 1)) ≤ D from le_sup_left)
          (subset_closure ⟨x, hx, y, hy, rfl⟩)
    apply le_antisymm (sup_le_sup_right (hW _) _)
    refine sup_le ?_ (le_sup_right : T (n + 2) ≤ D)
    have hK : K n ≤ closure (simsCoreCommutatorWords s n) ⊔ T (n + 1) := by
      rw [ih]
      exact le_sup_left
    calc
      K (n + 1) ≤ ⁅closure (simsCoreCommutatorWords s n) ⊔ T (n + 1), C⁆ :=
        commutator_mono_left hK
      _ ≤ D := simsSupCommutator_le_mod_normal _ _ _ _ hgen
        ((commutator_mono_right (le_top : C ≤ ⊤)).trans (le_sup_right : T (n + 2) ≤ D))

/-- The core's iterated commutator words generate every ambient layer at
weight at least two if the core generates the second layer. -/
theorem simsCoreCommutatorWords_generate_layer (s : Set G)
    (h₂ : (⊤ : Subgroup G).lowerCentralSeries 1 ≤
      (closure s).lowerCentralSeries 1 ⊔ (⊤ : Subgroup G).lowerCentralSeries 2)
    (n : ℕ) :
    closure (simsCoreCommutatorWords s (n + 1)) ⊔ (⊤ : Subgroup G).lowerCentralSeries (n + 2) =
      (⊤ : Subgroup G).lowerCentralSeries (n + 1) := by
  rw [simsCoreCommutatorWords_sup]
  exact le_antisymm
    (sup_le (lowerCentralSeries_mono _ le_top)
      ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ _)))
    (simsCore_lowerCentralSeries_le_sup (closure s) h₂ n)

end Erdos1160.Higman

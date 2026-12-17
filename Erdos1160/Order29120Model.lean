module

public import Erdos1160.Order29120Generation

/-!
# A permutation model at order 29120

The stabilizer is specified by left translations and an automorphism
of order seven. An element moving the distinguished point inverts that
automorphism. The automorphism fixes just the distinguished point and
the identity of the regular orbit.
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order29120

variable {G R : Type} [Group G] [Fintype G] [IsSimpleGroup G] [Group R]

def actor (a : MulAut R) : Perm (Option R) := a.toEquiv.optionCongr

def translation (x : R) : Perm (Option R) := (Equiv.mulLeft x).optionCongr

def model (a : MulAut R) (j : Perm (Option R)) : Subgroup (Perm (Option R)) :=
  closure (insert (actor a) (insert j (Set.range translation)))

def Admissible (a : MulAut R) (j : Perm (Option R)) : Prop :=
  orderOf (actor a) = 7 ∧ Nat.card (Function.fixedPoints (actor a)) ≤ 2 ∧
    j * actor a * j⁻¹ = (actor a)⁻¹

def Modeled (R G : Type) [Group R] [Group G] : Prop :=
  ∃ (a : MulAut R) (j : Perm (Option R)), Admissible a j ∧ Nonempty (G ≃* model a j)

private theorem fixed_card [Finite R] (b : MulAut R) (hb : ∀ x, b x = x → x = 1) :
    Nat.card (Function.fixedPoints (actor b)) ≤ 2 := by
  classical
  rw [Nat.card_coe_set_eq]
  have hs : Function.fixedPoints (actor b) ⊆ ({none, some 1} : Set (Option R)) := by
    rintro (_ | x) h
    · exact Set.mem_insert _ _
    · have he : some (b x) = some x := h
      rw [hb x (Option.some.inj he)]
      simp
  exact (Set.ncard_le_ncard hs).trans (by simp)

theorem modeled (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G)
    {P : Sylow 2 G} {a j : G} (ha : orderOf a = 7) (hi : j * a * j⁻¹ = a⁻¹)
    (hp : a • P = P) (hj : j • P ≠ P) (hq : a • (j • P) = j • P)
    (e : R ≃* P) : Modeled R G := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Finite R := Finite.of_injective e e.injective
  obtain ⟨f, hf, hf'⟩ := coordinates hG hns hj e
  let ρ := f.symm.permCongrHom.toMonoidHom.comp (toPermHom G (Sylow 2 G))
  have hρ : Function.Injective ρ := f.symm.permCongrHom.injective.comp (faithful hG hns)
  have he (g : G) (x : Option R) : f (ρ g x) = g • f x := f.apply_symm_apply _
  let u : normalizer (P : Set G) := ⟨a, Sylow.smul_eq_iff_mem_normalizer.mp hp⟩
  let c := P.toSubgroup.normalizerMonoidHom u
  let b := (e.trans c).trans e.symm
  have hb (x : R) : (e (b x) : G) = a * (e x : G) * a⁻¹ := by
    have h : e (b x) = c (e x) := e.apply_symm_apply _
    rw [h]
    rfl
  have hfix (x : R) (hx : b x = x) : x = 1 := by
    have hm : (e x : G) ∈ centralizer ({a} : Set G) := by
      have h := hb x
      rw [hx] at h
      exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h.symm).symm
    obtain ⟨_, _, hc⟩ := (seven hG hns).generator ha
    rw [hc] at hm
    have h₇ := (zpowers a).orderOf_dvd_natCard hm
    rw [Nat.card_zpowers, ha] at h₇
    have h₂ := P.toSubgroup.orderOf_dvd_natCard (e x).property
    rw [two_card hG] at h₂
    have hd : orderOf (e x : G) ∣ 1 := Nat.dvd_gcd h₂ h₇
    apply e.injective
    rw [map_one]
    exact Subtype.ext (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd))
  have hactor : ρ a = actor b := by
    apply Equiv.ext
    intro x
    apply f.injective
    rw [he]
    cases x with
    | none => change a • f none = f none; rw [hf, hp]
    | some x =>
      change a • f (some x) = f (some (b x))
      rw [hf', hf', hb, mul_smul, inv_smul_eq_iff.mpr hq.symm, mul_smul]
  have htranslation (x : R) : ρ (e x : G) = translation x := by
    apply Equiv.ext
    intro y
    apply f.injective
    rw [he]
    cases y with
    | none =>
      change (e x : G) • f none = f none
      rw [hf]
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer (e x).property)
    | some y =>
      change (e x : G) • f (some y) = f (some (x * y))
      rw [hf', hf', map_mul, Subgroup.coe_mul, mul_smul]
  refine ⟨b, ρ j, ⟨?_, fixed_card b hfix, ?_⟩, ?_⟩
  · rw [← hactor, orderOf_injective ρ hρ, ha]
  · rw [← hactor, ← map_inv, ← map_mul, ← map_mul, hi, map_inv]
  have hr : ρ.range = model b (ρ j) := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      let K := (model b (ρ j)).comap ρ
      change g ∈ K
      apply generated hG hns ha hp hj K _ _ _ g
      · intro t ht
        obtain ⟨x, hx⟩ := e.surjective (⟨t, ht⟩ : P)
        have h : ρ t = translation x := by
          have he' : (e x : G) = t := congrArg Subtype.val hx
          rw [← he', htranslation]
        exact Subgroup.mem_comap.mpr (subset_closure (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ ⟨x, h.symm⟩)))
      · exact Subgroup.mem_comap.mpr (subset_closure (Set.mem_insert_iff.mpr (.inl hactor)))
      · exact Subgroup.mem_comap.mpr (subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · apply (closure_le _).mpr
      rintro _ (rfl | rfl | ⟨x, rfl⟩)
      · exact ⟨a, hactor⟩
      · exact ⟨j, rfl⟩
      · exact ⟨_, htranslation x⟩
  exact ⟨(MonoidHom.ofInjective hρ).trans (MulEquiv.subgroupCongr hr)⟩

end Erdos1160.Order29120

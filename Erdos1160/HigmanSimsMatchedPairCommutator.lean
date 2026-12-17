module

public import Erdos1160.HigmanSimsMatchedPairs

meta import Lean.Elab.Tactic.Omega

/-!
# Commutators of degreewise matched pairs
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- Projection killing a term of the ordinary lower central series. -/
abbrev simsWeightProjection (G : Type*) [Group G] (cut : ℕ) :
    G →* G ⧸ simsWeightSubgroup G cut :=
  QuotientGroup.mk' (simsWeightSubgroup G cut)

/-- A commutator lies in every term at or below the sum of its input weights. -/
theorem simsWeightCommutator_mem {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : k ≤ i + j)
    {a b : G} (ha : a ∈ simsWeightSubgroup G i) (hb : b ∈ simsWeightSubgroup G j) :
    ⁅a, b⁆ ∈ simsWeightSubgroup G k :=
  simsWeightSubgroup_antitone hk (simsWeightSubgroup_commutator_le hi hj
    (commutator_mem_commutator ha hb))

private theorem simsRightKernel_mem {k ξ : ℕ}
    (e : simsWeightStrip G k (k + ξ) ≃* simsWeightStrip H k (k + ξ))
    {z : G × H} (hz₀ : z.1 = 1) (hz₁ : z.2 ∈ simsWeightSubgroup H (k + ξ)) :
    z ∈ simsWeightMatchedPairs e := by
  refine mem_simsMatchedPairs.mpr ⟨⟨hz₀.symm ▸ one_mem _, ?_⟩, 1, ?_, ?_⟩
  · exact simsWeightSubgroup_antitone (Nat.le_add_right _ _) hz₁
  · simp only [hz₀, map_one, Subgroup.coe_one]
  · have hq : QuotientGroup.mk' (simsWeightSubgroup H (k + ξ)) z.2 = 1 :=
      (QuotientGroup.eq_one_iff z.2).mpr hz₁
    simpa only [map_one, Subgroup.coe_one] using hq.symm

private theorem simsRightKernel_mem_normalizer {k ξ r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hcut : k + ξ ≤ r + k)
    (e : simsWeightStrip G k (k + ξ) ≃* simsWeightStrip H k (k + ξ))
    {z : G × H} (hz₀ : z.1 = 1) (hz₁ : z.2 ∈ simsWeightSubgroup H r) :
    z ∈ normalizer (simsWeightMatchedPairs e : Set (G × H)) := by
  let q := simsWeightProjection G (k + ξ)
  let p := simsWeightProjection H (k + ξ)
  obtain ⟨a, b⟩ := z
  apply simsMatchedPairs_mem_normalizer a b
  intro u
  change e (MulAut.conjNormal (q a) u) = MulAut.conjNormal (p b) (e u)
  have ha : a = 1 := hz₀
  rw [ha, map_one, map_one]
  change e u = MulAut.conjNormal (p b) (e u)
  apply Subtype.ext
  obtain ⟨v, hv, hqv⟩ := mem_map.mp (e u).property
  have hkill : p ⁅b, v⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (simsWeightCommutator_mem hr hk hcut hz₁ hv)
  have hc : Commute (p b) (p v) :=
    commutatorElement_eq_one_iff_commute.mp (by rwa [← map_commutatorElement p])
  rw [MulAut.conjNormal_apply, ← hqv, hc.eq, mul_assoc, mul_inv_cancel, mul_one]

private theorem simsInverseFirst_conj_eq {P : Type*} [Group P] (a b : P) :
    (a * b) * inverseFirstCommutator a b * (a * b)⁻¹ = ⁅a, b⁆ := by
  simp [inverseFirstCommutator, commutatorElement_def, mul_assoc]

/-- The ordinary weight bound and common generator words make the matched
pairs a commutator filtration. The comparison at weight `i+j` uses only
that strip's own projected words. -/
theorem simsWeightMatchedPairs_commutator_le_of_words {i j ξ n : ℕ} (hi : 0 < i) (hj : 0 < j)
    (eᵢ : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
    (eⱼ : simsWeightStrip G j (j + ξ) ≃* simsWeightStrip H j (j + ξ))
    (e : simsWeightStrip G (i + j) (i + j + ξ) ≃* simsWeightStrip H (i + j) (i + j + ξ))
    (s t : Set (G × H)) (hs : s ⊆ (simsWeightMatchedPairs eᵢ : Set (G × H)))
    (ht : t ⊆ (simsWeightMatchedPairs eⱼ : Set (G × H)))
    (hsg : (closure s).map (MonoidHom.fst G H) = simsWeightSubgroup G i)
    (htg : (closure t).map (MonoidHom.fst G H) = simsWeightSubgroup G j)
    (x : Fin n → simsWeightStrip G (i + j) (i + j + ξ))
    (y : Fin n → simsWeightStrip H (i + j) (i + j + ξ))
    (hx : closure (Set.range x) = ⊤) (he : ∀ a, e (x a) = y a)
    (conjWord : (G × H) → Fin n → List (Fin n × ℕ))
    (hc₀ : ∀ z ∈ s ∪ t, ∀ a, inverseFirstStripCommutator
      (simsWeightProjection G (i + j + ξ) z.1) (x a) = evalPowerWord x (conjWord z a))
    (hc₁ : ∀ z ∈ s ∪ t, ∀ a, inverseFirstStripCommutator
      (simsWeightProjection H (i + j + ξ) z.2) (y a) = evalPowerWord y (conjWord z a))
    (bracketWord : (G × H) → (G × H) → List (Fin n × ℕ))
    (hb₀ : ∀ a ∈ s, ∀ b ∈ t, simsWeightProjection G (i + j + ξ)
      (inverseFirstCommutator a.1 b.1) = ((evalPowerWord x (bracketWord a b) : simsWeightStrip G (i + j) (i + j + ξ)) : G ⧸ _))
    (hb₁ : ∀ a ∈ s, ∀ b ∈ t, simsWeightProjection H (i + j + ξ)
      (inverseFirstCommutator a.2 b.2) = ((evalPowerWord y (bracketWord a b) : simsWeightStrip H (i + j) (i + j + ξ)) : H ⧸ _)) :
    ⁅simsWeightMatchedPairs eᵢ, simsWeightMatchedPairs eⱼ⁆ ≤ simsWeightMatchedPairs e := by
  let D := simsWeightMatchedPairs e
  let q := simsWeightProjection G (i + j + ξ)
  let p := simsWeightProjection H (i + j + ξ)
  let s' : Set (G × H) := {z | z.1 = 1 ∧ z.2 ∈ simsWeightSubgroup H (i + ξ)}
  let t' : Set (G × H) := {z | z.1 = 1 ∧ z.2 ∈ simsWeightSubgroup H (j + ξ)}
  have hsk : (simsWeightProjection H (i + ξ)).ker ≤ simsWeightSubgroup H i := by
    rw [simsWeightProjection, QuotientGroup.ker_mk']
    exact simsWeightSubgroup_antitone (Nat.le_add_right _ _)
  have htk : (simsWeightProjection H (j + ξ)).ker ≤ simsWeightSubgroup H j := by
    rw [simsWeightProjection, QuotientGroup.ker_mk']
    exact simsWeightSubgroup_antitone (Nat.le_add_right _ _)
  have hsource₀ : simsWeightMatchedPairs eᵢ = closure (s ∪ s') := by
    simpa only [s', simsWeightProjection, QuotientGroup.ker_mk'] using simsMatchedPairs_eq_closure s hs hsg hsk
  have hsource₁ : simsWeightMatchedPairs eⱼ = closure (t ∪ t') := by
    simpa only [t', simsWeightProjection, QuotientGroup.ker_mk'] using simsMatchedPairs_eq_closure t ht htg htk
  have hnormal (z : G × H) (hz : z ∈ s ∪ t) : z ∈ normalizer (D : Set (G × H)) := by
    obtain ⟨a, b⟩ := z
    apply simsMatchedPairs_mem_normalizer a b
    exact simsMarkedStripEquiv_conj_of_words e x y hx he (q a) (p b) (conjWord (a, b))
      (hc₀ (a, b) hz) (hc₁ (a, b) hz)
  have hnormal₀ : s ∪ s' ⊆ normalizer (D : Set (G × H)) := by
    rintro z (hz | ⟨hz₀, hz₁⟩)
    · exact hnormal z (Or.inl hz)
    · exact simsRightKernel_mem_normalizer (by omega) (by omega) (by omega) e hz₀ hz₁
  have hnormal₁ : t ∪ t' ⊆ normalizer (D : Set (G × H)) := by
    rintro z (hz | ⟨hz₀, hz₁⟩)
    · exact hnormal z (Or.inr hz)
    · exact simsRightKernel_mem_normalizer (by omega) (by omega) (by omega) e hz₀ hz₁
  have hmixed (a b : G × H) (ha : a ∈ s') (hb : b.2 ∈ simsWeightSubgroup H j) : ⁅a, b⁆ ∈ D :=
    simsRightKernel_mem e (by change ⁅a.1, b.1⁆ = 1; rw [ha.1, commutatorElement_one_left])
      (simsWeightCommutator_mem (by omega) hj (by omega) ha.2 hb)
  have hmixed' (a b : G × H) (ha : a.2 ∈ simsWeightSubgroup H i) (hb : b ∈ t') : ⁅a, b⁆ ∈ D :=
    simsRightKernel_mem e (by change ⁅a.1, b.1⁆ = 1; rw [hb.1, commutatorElement_one_right])
      (simsWeightCommutator_mem hi (by omega) (by omega) ha hb.2)
  rw [hsource₀, hsource₁]
  apply simsCommutator_closure_le_of_normalizer D _ _ hnormal₀ hnormal₁
  rintro a (ha | ha) b (hb | hb)
  · obtain ⟨⟨ha₀, ha₁⟩, _⟩ := mem_simsMatchedPairs.mp (hs ha)
    obtain ⟨⟨hb₀', hb₁'⟩, _⟩ := mem_simsMatchedPairs.mp (ht hb)
    let z := inverseFirstCommutator a b
    have hz₀ : z.1 ∈ simsWeightSubgroup G (i + j) :=
      simsWeightCommutator_mem hi hj le_rfl (inv_mem ha₀) (inv_mem hb₀')
    have hz₁ : z.2 ∈ simsWeightSubgroup H (i + j) :=
      simsWeightCommutator_mem hi hj le_rfl (inv_mem ha₁) (inv_mem hb₁')
    have hw : e (evalPowerWord x (bracketWord a b)) = evalPowerWord y (bracketWord a b) := by
      change e.toMonoidHom (evalPowerWord x (bracketWord a b)) = _
      rw [map_evalPowerWord, show e.toMonoidHom ∘ x = y from funext he]
    have hz : z ∈ D := mem_simsMatchedPairs.mpr
      ⟨⟨hz₀, hz₁⟩, evalPowerWord x (bracketWord a b), (hb₀ a ha b hb).symm,
        (congrArg Subtype.val hw).trans (hb₁ a ha b hb).symm⟩
    have hab := (normalizer (D : Set (G × H))).mul_mem
      (hnormal a (Or.inl ha)) (hnormal b (Or.inr hb))
    have hh := (mem_normalizer_iff.mp hab z).mp hz
    rwa [simsInverseFirst_conj_eq] at hh
  · exact hmixed' a b (mem_simsMatchedPairs.mp (hs ha)).1.2 hb
  · exact hmixed a b ha (mem_simsMatchedPairs.mp (ht hb)).1.2
  · exact hmixed a b ha (simsWeightSubgroup_antitone (Nat.le_add_right _ _) hb.2)

end Erdos1160.Higman

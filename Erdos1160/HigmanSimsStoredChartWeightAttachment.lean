module

public import Erdos1160.HigmanSimsMatchedPairProjection
public import Erdos1160.HigmanSimsMarkedQuotientAdapter
public import Erdos1160.HigmanSimsStoredChartWords

/-!
# Actual marked quotient strips from recorded words
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G H : Type*} [Group G] [Group H]

/-- Project an actual weight subgroup onto its image in a lower central quotient. -/
def simsWeightStripMap (G : Type*) [Group G] (k cut : ℕ) :
    simsWeightSubgroup G k →* simsWeightStrip G k cut :=
  ((simsWeightProjection G cut).comp (simsWeightSubgroup G k).subtype).codRestrict _
    fun a => mem_map_of_mem _ a.property

theorem simsWeightStripMap_surjective (G : Type*) [Group G] (k cut : ℕ) :
    Function.Surjective (simsWeightStripMap G k cut) := by
  intro x
  obtain ⟨g, hg, h⟩ := mem_map.mp x.property
  exact ⟨⟨g, hg⟩, Subtype.ext h⟩

theorem simsWeightStripMap_ker (G : Type*) [Group G] (k cut : ℕ) :
    (simsWeightStripMap G k cut).ker = (simsWeightSubgroup G cut).comap (simsWeightSubgroup G k).subtype := by
  ext a
  rw [MonoidHom.mem_ker, mem_comap]
  constructor
  · intro h
    exact (QuotientGroup.eq_one_iff (a : G)).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((QuotientGroup.eq_one_iff (a : G)).mpr h)

private theorem simsWeightStripMap_kills_marks {n k cut : ℕ} (weight : Fin n → ℕ)
    (x : Fin n → simsWeightSubgroup G k) (hx : ∀ a, (x a : G) ∈ simsWeightSubgroup G (weight a)) :
    ∀ a, cut ≤ weight a → simsWeightStripMap G k cut (x a) = 1 := by
  intro a ha
  exact MonoidHom.mem_ker.mp (by
    rw [simsWeightStripMap_ker]
    exact simsWeightSubgroup_antitone ha (hx a))

/-- The exact relative indices of an actual weight chart are retained beyond
its kernel prefix. The killed entries have relative index one. -/
theorem simsWeightStripMap_relIndex_of_weight_prefix {n k cut i : ℕ} (weight : Fin n → ℕ)
    (x : Fin n → simsWeightSubgroup G k) (r : Fin n → ℕ)
    (hw : ∀ a, (x a : G) ∈ simsWeightSubgroup G (weight a))
    (hcut : ∀ a, a.val < i ↔ cut ≤ weight a)
    (hker : (simsWeightSubgroup G cut).comap (simsWeightSubgroup G k).subtype ≤ generatorPrefix x i)
    (hr : ∀ a, (generatorPrefix x a.val).relIndex (generatorPrefix x (a.val + 1)) = r a) (a : Fin n) :
    (generatorPrefix (simsWeightStripMap G k cut ∘ x) a.val).relIndex
      (generatorPrefix (simsWeightStripMap G k cut ∘ x) (a.val + 1)) =
      if weight a < cut then r a else 1 := by
  have hker' : (simsWeightStripMap G k cut).ker ≤ generatorPrefix x i := by
    rwa [simsWeightStripMap_ker]
  have h := simsGeneratorPrefix_relIndex_of_kernel_prefix (simsWeightStripMap G k cut) x r i hker'
    (fun j hj => simsWeightStripMap_kills_marks weight x hw j ((hcut j).mp hj)) hr a
  by_cases ha : weight a < cut
  · have hj : ¬a.val < i := fun h' => (not_le_of_gt ha) ((hcut a).mp h')
    simpa only [ite_eq_right hj, ite_eq_left ha] using h
  · have hj := (hcut a).mpr (Nat.le_of_not_gt ha)
    simpa only [ite_eq_left hj, ite_eq_right ha] using h

private theorem simsWeightStripMap_marks_generate {n k cut : ℕ}
    (x : Fin n → simsWeightSubgroup G k) (hx : closure (Set.range x) = ⊤) :
    closure (Set.range (simsWeightStripMap G k cut ∘ x)) = ⊤ := by
  rw [Set.range_comp, ← MonoidHom.map_closure, hx,
    Subgroup.map_top_of_surjective _ (simsWeightStripMap_surjective G k cut)]

private theorem exists_simsWeightCut_prefix {n : ℕ} (weight : Fin n → ℕ)
    (horder : Antitone weight) (cut : ℕ) : ∃ i, ∀ a, a.val < i ↔ cut ≤ weight a := by
  classical
  let afterCut (i : ℕ) := ∀ a : Fin n, i ≤ a.val → weight a < cut
  have hex : ∃ i, afterCut i := ⟨n, fun a ha => ((Nat.not_le_of_lt a.isLt) ha).elim⟩
  refine ⟨Nat.find hex, fun a => ⟨?_, ?_⟩⟩
  · intro ha
    by_contra hn
    have hw : weight a < cut := Nat.lt_of_not_ge hn
    have ha' : afterCut a.val := by
      intro b hb
      exact (horder (show a ≤ b from hb)).trans_lt hw
    exact (Nat.not_le_of_lt ha) (Nat.find_min' hex ha')
  · intro ha
    by_contra hn
    exact (Nat.not_le_of_lt ((Nat.find_spec hex) a (Nat.le_of_not_gt hn))) ha

/-- Weight-filtered actual charts with common earlier stored words give a
marked comparison of their quotient images. The kernel-prefix condition
is the generation of the next lower central term by the higher marks. -/
theorem exists_simsWeightStripEquiv_of_storedWords [Finite G] [Finite H] {n k ξ cut : ℕ}
    (hk : 0 < k) (hdepth : cut ≤ k + ξ + 1) (weight : Fin n → ℕ) (horder : Antitone weight)
    (hweight : ∀ a, k ≤ weight a)
    (x : Fin n → simsWeightSubgroup G k) (y : Fin n → simsWeightSubgroup H k)
    (hwx : ∀ a, (x a : G) ∈ simsWeightSubgroup G (weight a))
    (hwy : ∀ a, (y a : H) ∈ simsWeightSubgroup H (weight a))
    (hx : closure (Set.range x) = ⊤) (hy : closure (Set.range y) = ⊤)
    (hkx : (simsWeightSubgroup G cut).comap (simsWeightSubgroup G k).subtype ≤
      closure (x '' {a | cut ≤ weight a}))
    (hky : (simsWeightSubgroup H cut).comap (simsWeightSubgroup H k).subtype ≤
      closure (y '' {a | cut ≤ weight a}))
    (raw₀ raw₁ : Fin n → ℕ) (hpos : ∀ a, 0 < raw₀ a)
    (hr : ∀ a, weight a < cut → raw₀ a = raw₁ a)
    (hrx : ∀ a, (generatorPrefix x a.val).relIndex (generatorPrefix x (a.val + 1)) = raw₀ a)
    (hry : ∀ a, (generatorPrefix y a.val).relIndex (generatorPrefix y (a.val + 1)) = raw₁ a)
    (ord : List (Fin n)) (power : Fin n → Fin n → ℕ)
    (hpowersupport : ∀ a b, power a b ≠ 0 → b < a)
    (hp₀ : ∀ a, x a ^ raw₀ a = evalPowerWord x (simsStoredCoefficientWord ord (power a)))
    (hp₁ : ∀ a, y a ^ raw₁ a = evalPowerWord y (simsStoredCoefficientWord ord (power a)))
    (comm₀ comm₁ : Fin n → Fin n → Fin n → ℕ)
    (hc₀ : ∀ a b, a < b → inverseFirstCommutator (x a) (x b) =
      evalPowerWord x (simsStoredCoefficientWord ord (comm₀ a b)))
    (hc₁ : ∀ a b, a < b → inverseFirstCommutator (y a) (y b) =
      evalPowerWord y (simsStoredCoefficientWord ord (comm₁ a b)))
    (hzero : ∀ a b c, weight c < weight a + weight b → comm₀ a b c = 0 ∧ comm₁ a b c = 0)
    (hprior : ∀ a b, a < b → ∀ c, weight a + weight b ≤ weight c →
      weight c - (weight a + weight b) < ξ → comm₀ a b c = comm₁ a b c) :
    ∃ e : simsWeightStrip G k cut ≃* simsWeightStrip H k cut, ∀ a,
      e (simsWeightStripMap G k cut (x a)) = simsWeightStripMap H k cut (y a) := by
  obtain ⟨i, hcut⟩ := exists_simsWeightCut_prefix weight horder cut
  have hs : {a : Fin n | a.val < i} = {a : Fin n | cut ≤ weight a} := Set.ext hcut
  have hkx' : (simsWeightSubgroup G cut).comap (simsWeightSubgroup G k).subtype ≤ generatorPrefix x i := by
    rwa [generatorPrefix, hs]
  have hky' : (simsWeightSubgroup H cut).comap (simsWeightSubgroup H k).subtype ≤ generatorPrefix y i := by
    rwa [generatorPrefix, hs]
  let r (a : Fin n) := if weight a < cut then raw₀ a else 1
  have hkeep (a : Fin n) (ha : weight a < cut) : r a = raw₀ a ∧ r a = raw₁ a := by
    exact ⟨ite_eq_left ha, (ite_eq_left ha).trans (hr a ha)⟩
  have hr' (a : Fin n) : 0 < r a := by
    by_cases ha : weight a < cut
    · simpa only [r, ite_eq_left ha] using hpos a
    · simp [r, ha]
  have hright (a : Fin n) := simsWeightStripMap_relIndex_of_weight_prefix weight y raw₁ hwy hcut hky' hry a
  have hright' (a : Fin n) :
      (generatorPrefix (simsWeightStripMap H k cut ∘ y) a.val).relIndex
        (generatorPrefix (simsWeightStripMap H k cut ∘ y) (a.val + 1)) = r a := by
    rw [hright a]
    by_cases ha : weight a < cut
    · simp only [r, ite_eq_left ha, hr a ha]
    · simp only [r, ite_eq_right ha]
  exact exists_simsProjectedMarkedEquiv_of_storedWords hk hdepth weight horder hweight
    (simsWeightStripMap G k cut) (simsWeightStripMap H k cut) x y
    (simsWeightStripMap_kills_marks weight x hwx) (simsWeightStripMap_kills_marks weight y hwy)
    (simsWeightStripMap_marks_generate x hx) (simsWeightStripMap_marks_generate y hy)
    r raw₀ raw₁ hr' hkeep (simsWeightStripMap_relIndex_of_weight_prefix weight x raw₀ hwx hcut hkx' hrx)
    hright' ord power hpowersupport hp₀ hp₁ comm₀ comm₁ hc₀ hc₁ hzero hprior

/-- Projecting a marked element between strips preserves its ambient representative. -/
theorem simsWeightStripTruncate_map_mark {i j c d : ℕ} (hij : i ≤ j) (hcd : c ≤ d)
    (a : simsWeightSubgroup G j) (b : simsWeightSubgroup G i) (hab : (a : G) = (b : G)) :
    simsWeightStripTruncate G hij hcd (simsWeightStripMap G j d a) = simsWeightStripMap G i c b := by
  apply Subtype.ext
  change simsWeightCutMap G hcd (simsWeightProjection G d (a : G)) = simsWeightProjection G c (b : G)
  rw [simsWeightCutMap_projection, hab]

/-- Comparisons on overlapping strips commute with projection if their
marks are the same actual elements on the shared positions. -/
theorem simsWeightStripEquiv_commutes_truncate_of_marks {n m i j c d : ℕ}
    (hij : i ≤ j) (hcd : c ≤ d)
    (e : simsWeightStrip G i c ≃* simsWeightStrip H i c)
    (E : simsWeightStrip G j d ≃* simsWeightStrip H j d)
    (x : Fin n → simsWeightSubgroup G j) (y : Fin n → simsWeightSubgroup H j)
    (u : Fin m → simsWeightSubgroup G i) (v : Fin m → simsWeightSubgroup H i)
    (f : Fin n → Fin m) (hx : closure (Set.range x) = ⊤)
    (hxmark : ∀ a, (x a : G) = (u (f a) : G))
    (hymark : ∀ a, (y a : H) = (v (f a) : H))
    (hlo : ∀ b, e (simsWeightStripMap G i c (u b)) = simsWeightStripMap H i c (v b))
    (hhi : ∀ a, E (simsWeightStripMap G j d (x a)) = simsWeightStripMap H j d (y a)) :
    e.toMonoidHom.comp (simsWeightStripTruncate G hij hcd) =
      (simsWeightStripTruncate H hij hcd).comp E.toMonoidHom := by
  apply MonoidHom.eq_of_eqOn_dense (simsWeightStripMap_marks_generate x hx)
  rintro _ ⟨a, rfl⟩
  change e (simsWeightStripTruncate G hij hcd (simsWeightStripMap G j d (x a))) =
    simsWeightStripTruncate H hij hcd (E (simsWeightStripMap G j d (x a)))
  rw [simsWeightStripTruncate_map_mark hij hcd _ _ (hxmark a), hlo, hhi,
    simsWeightStripTruncate_map_mark hij hcd _ _ (hymark a)]

end Erdos1160.Higman

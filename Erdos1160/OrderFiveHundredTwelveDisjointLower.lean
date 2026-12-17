module

public import Erdos1160.HigmanDisjointCount

/-!
# Disjoint Higman families of order 512
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160.Higman

open Classical in
/-- The classes represented by spanning Higman families without bad directions. -/
private noncomputable def retainedHigmanClasses (d k : ℕ) :
    Finset (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  (spanningWithoutBadQuadraticDirection d k).image (hclass d k)

open Classical in
private theorem retained_higman_count (d k : ℕ) (hk : k ≤ d * (d + 1) / 2) :
    (∏ i : Fin k, (2 ^ (d * (d + 1) / 2) - 2 ^ i.val)) ≤
      glCard d * glCard k * #(retainedHigmanClasses d k) +
        (2 ^ d - 1) * 2 ^ (k * (d * (d + 1) / 2 - d)) := by
  let S := spanning d k
  let T := spanningWithoutBadQuadraticDirection d k
  let U := (univ : Finset (Idx d → Fin k → ZMod 2)).filter
    fun b => ∃ v : Fin d → ZMod 2, v ≠ 0 ∧ BadQuadraticDirection b v
  have hTS : T ⊆ S := filter_subset _ _
  have hbad : S \ T ⊆ U := by
    intro b hb
    obtain ⟨hbS, hbT⟩ := mem_sdiff.mp hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra h
    exact hbT (mem_filter.mpr ⟨hbS, by simpa only [BadQuadraticDirection] using h⟩)
  have hfib : #T ≤ glCard d * glCard k * #(retainedHigmanClasses d k) := by
    unfold retainedHigmanClasses
    refine card_le_mul_card_image (f := hclass d k) _ _ fun a ha => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    apply (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
    exact card_fiber_le d k b (mem_filter.mp hb).1
  calc
    _ = #S := (card_spanning_eq_prod d k hk).symm
    _ = #T + #(S \ T) := by rw [add_comm, card_sdiff_add_card_eq_card hTS]
    _ ≤ _ := Nat.add_le_add hfib ((card_le_card hbad).trans (card_bad_quadratic_families_le d k))

private theorem retained_higman_classes_lower (d k B : ℕ) (hk : k ≤ d * (d + 1) / 2)
    (h : glCard d * glCard k * B + (2 ^ d - 1) * 2 ^ (k * (d * (d + 1) / 2 - d)) <
      ∏ i : Fin k, (2 ^ (d * (d + 1) / 2) - 2 ^ i.val)) :
    B + 1 ≤ #(retainedHigmanClasses d k) :=
  Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right (h.trans_le (retained_higman_count d k hk)))

open Classical in
private theorem retained_higman_classes_disjoint {d k d' k' : ℕ} (hne : d ≠ d') :
    Disjoint (retainedHigmanClasses d k) (retainedHigmanClasses d' k') := by
  refine disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨b, hb, h⟩ := mem_image.mp hz
  obtain ⟨b', hb', h'⟩ := mem_image.mp hz'
  change cls (FiniteGrp.of (HG b)) = z at h
  change cls (FiniteGrp.of (HG b')) = z at h'
  obtain ⟨e⟩ := (cls_eq_iff _ _).mp (h.trans h'.symm)
  have hbspan : Spans b := (mem_filter.mp (mem_filter.mp hb).1).2
  have hbspan' : Spans b' := (mem_filter.mp (mem_filter.mp hb').1).2
  exact hne (higman_dimensions_eq hbspan hbspan' e).1

open Classical in
private theorem retained_higman_classes_in_gap {m d k : ℕ} (hdk : d + k = m) :
    (↑(retainedHigmanClasses d k) : Set _) ⊆
      cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ m} \
        doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ (m - 1)}) := by
  intro z hz
  obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hz)
  obtain ⟨hspan, hgood⟩ := mem_filter.mp hb
  refine ⟨⟨FiniteGrp.of (HG b), hdk ▸ card_HG b, rfl⟩, ?_⟩
  rintro ⟨_, ⟨G, -, rfl⟩, heq⟩
  rw [doubleClass_cls, hclass, cls_eq_iff] at heq
  exact hgood (exists_bad_quadratic_direction_of_double
    (by simpa only [spanning, mem_filter, mem_univ, true_and] using hspan) heq.some)

private theorem sum_card_le_of_disjoint_cover {α : Type*} {β : Type*} {S : Finset α}
    {F : α → Finset β} {U : Set β} (hU : U.Finite) (hd : (S : Set α).PairwiseDisjoint F)
    (hcover : ∀ i ∈ S, (↑(F i) : Set β) ⊆ U) :
    (∑ i ∈ S, #(F i)) ≤ U.ncard := by
  rw [← card_disjiUnion S F hd, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ hU
  intro x hx
  change x ∈ S.disjiUnion F hd at hx
  rw [mem_disjiUnion] at hx
  obtain ⟨i, hi, hx⟩ := hx
  exact hcover i hi hx

open Classical in
/-- The retained families of different first dimensions contribute disjointly
to the gap between groups of order 512 and groups of order 256. -/
theorem g_five_hundred_twelve_disjoint_gap_le :
    8444705 ≤ g 512 - g 256 := by
  let ds : Finset ℕ := {3, 4, 5, 6, 7, 8}
  let T (d : ℕ) := retainedHigmanClasses d (9 - d)
  let Q := cls '' {G : FiniteGrp.{0} | Nat.card G = 512}
  let P := cls '' {G : FiniteGrp.{0} | Nat.card G = 256}
  let W := doubleClass '' P
  have hWQ : W ⊆ Q := by
    rintro z ⟨y, hy, rfl⟩
    exact doubleClass_mapsTo 256 hy
  have hdiff : (Q \ W).ncard = g 512 - g 256 := by
    rw [Set.ncard_sdiff' hWQ (classes_finite _)]
    change Q.ncard - (doubleClass '' P).ncard = _
    rw [(doubleClass_injOn 256).ncard_image]
    rfl
  have hdisj : (ds : Set ℕ).PairwiseDisjoint T :=
    fun a _ b _ hne => retained_higman_classes_disjoint hne
  have hcounts : (∑ d ∈ ds, #(T d)) ≤ g 512 - g 256 := by
    rw [← hdiff]
    have hfin : (Q \ W).Finite := (classes_finite 512).sdiff
    refine sum_card_le_of_disjoint_cover (S := ds) (F := T) hfin hdisj ?_
    intro d hd
    have hd9 : d ≤ 9 := by
      simp only [ds, mem_insert, mem_singleton] at hd
      omega
    exact retained_higman_classes_in_gap (d := d) (k := 9 - d) (m := 9) (Nat.add_sub_of_le hd9)
  unfold ds at hcounts
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton] at hcounts
  have h3 : 1 ≤ #(T 3) := retained_higman_classes_lower 3 6 0 (by decide) (by decide +kernel)
  have h4 : 5418 ≤ #(T 4) := retained_higman_classes_lower 4 5 5417 (by decide) (by decide +kernel)
  have h5 : 5716436 ≤ #(T 5) :=
    retained_higman_classes_lower 5 4 5716435 (by decide) (by decide +kernel)
  have h6 : 2722776 ≤ #(T 6) :=
    retained_higman_classes_lower 6 3 2722775 (by decide) (by decide +kernel)
  have h7 : 73 ≤ #(T 7) := retained_higman_classes_lower 7 2 72 (by decide) (by decide +kernel)
  have h8 : 1 ≤ #(T 8) := retained_higman_classes_lower 8 1 0 (by decide) (by decide +kernel)
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.g_five_hundred_twelve_disjoint_gap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.g_five_hundred_twelve_disjoint_gap_le

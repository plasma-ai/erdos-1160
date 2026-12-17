module

public import Erdos1160.Order20160BinaryMaximal

/-!
# An abelian intersection of order sixteen

If its normalizer cuts a Sylow subgroup in a subgroup of order 32,
the two conjugate intersections in that subgroup overlap in order
eight. That overlap is central in the subgroup of order 32. Every
conjugate of the overlap in the original intersection meets it
nontrivially, forcing the whole normalizer to preserve the Sylow subgroup.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order20160

set_option maxHeartbeats 3200000

variable {G : FiniteGrp.{0}}

private theorem central_overlap (hG : Nat.card G = 20160)
    (D : Subgroup G) [IsMulCommutative D] (hd : Nat.card D = 16)
    (P : Sylow 2 G) (hp : D ≤ P.toSubgroup)
    (ha : Nat.card (normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) = 32) :
    ∃ E : Subgroup G, E ≤ D ∧ Nat.card E = 8 ∧
      normalizer (D : Set G) ⊓ P.toSubgroup ≤ centralizer (E : Set G) := by
  let N := normalizer (D : Set G)
  let A := N ⊓ P.toSubgroup
  have hap : A ≤ P.toSubgroup := inf_le_right
  have hda : D ≤ A := le_inf D.le_normalizer hp
  have hn : P.toSubgroup ≤ normalizer (A : Set G) := by
    apply (normal_subgroupOf_iff_le_normalizer hap).mp
    apply normal_of_index_eq_two
    rw [index_eq_card_div, Nat.card_congr (subgroupOfEquivOfLe hap).toEquiv, two_size hG P, ha]
  have hn' : ¬ P.toSubgroup ≤ N := by
    intro he
    rw [inf_of_le_right he, two_size hG P] at ha
    contradiction
  obtain ⟨g, hg, hg'⟩ := IsConcreteLE.not_le_iff_exists.mp hn'
  let f := (MulAut.conj g).toMonoidHom
  let R := D.map f
  have hra : R ≤ A := (map_mono hda).trans_eq (mem_normalizer_iff_map_conj_eq.mp (hn hg))
  have hr : Nat.card R = 16 := (card_map_of_injective (MulAut.conj g).injective).trans hd
  have he : R ≠ D := fun he => hg' (mem_normalizer_iff_map_conj_eq.mpr he)
  let E := D ⊓ R
  have hED : E ≤ D := inf_le_left
  have hlt : Nat.card E < Nat.card D := card_lt_of_lt (lt_of_le_of_ne hED (fun he' =>
    he (eq_of_le_of_card_ge (he'.ge.trans inf_le_right) (by omega)).symm))
  have hb := product_bound hda hra
  have he8 : Nat.card E = 8 := by
    have hm := card_dvd_of_le hED
    rw [hd] at hm
    change Nat.card D * Nat.card R ≤ Nat.card A * Nat.card E at hb
    rw [hd, hr, ha] at hb
    have hh : Nat.card E ≤ 8 :=
      (by decide : ∀ e ∈ (16 : ℕ).divisors, e < 16 → e ≤ 8) _
        (Nat.mem_divisors.mpr ⟨hm, by decide⟩) (by omega)
    omega
  have hsup : D ⊔ R = A := by
    apply eq_of_le_of_card_ge (sup_le hda hra)
    have hi := product_bound (show D ≤ D ⊔ R from le_sup_left) (show R ≤ D ⊔ R from le_sup_right)
    change Nat.card A = 32 at ha
    change Nat.card D * Nat.card R ≤ Nat.card (D ⊔ R : Subgroup G) * Nat.card E at hi
    rw [hd, hr, he8] at hi
    omega
  have hrc : R ≤ centralizer (R : Set G) :=
    (map_mono D.le_centralizer).trans (map_centralizer_le_centralizer_image _ _)
  refine ⟨E, hED, he8, ?_⟩
  change A ≤ _
  rw [← hsup]
  exact sup_le (D.le_centralizer.trans (centralizer_le hED))
    (hrc.trans (centralizer_le (show E ≤ R from inf_le_right)))

private theorem preserves_sylow (hG : Nat.card G = 20160) (h : Remaining G)
    (D : Subgroup G) [IsMulCommutative D] (hd : Nat.card D = 16)
    (P : Sylow 2 G) (hp : D ≤ P.toSubgroup) (hmax : MaxIntersection G 16)
    (ha : Nat.card (normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) = 32) :
    normalizer (D : Set G) ≤ normalizer (P : Set G) := by
  let A := normalizer (D : Set G) ⊓ P.toSubgroup
  obtain ⟨E, he, he8, hc⟩ := central_overlap hG D hd P hp ha
  intro g hg
  let f := (MulAut.conj g).toMonoidHom
  have hf : Function.Injective f := (MulAut.conj g).injective
  have he' : E.map f ≤ D := (map_mono he).trans_eq (mem_normalizer_iff_map_conj_eq.mp hg)
  let B := E ⊓ E.map f
  have h2 : 2 ∣ Nat.card B := by
    have hb := product_bound he he'
    rw [card_map_of_injective hf, he8, hd] at hb
    have hm := card_dvd_of_le (show B ≤ E from inf_le_left)
    rw [he8] at hm
    exact (by decide : ∀ b ∈ (8 : ℕ).divisors, 8 * 8 ≤ 16 * b → 2 ∣ b) _
      (Nat.mem_divisors.mpr ⟨hm, by decide⟩) hb
  have h1 : A ≤ centralizer (B : Set G) :=
    hc.trans (centralizer_le (show B ≤ E from inf_le_left))
  have h2' : A.map f ≤ centralizer (B : Set G) := by
    have hm : A.map f ≤ centralizer (E.map f : Set G) :=
      (map_mono hc).trans (map_centralizer_le_centralizer_image _ _)
    exact hm.trans (centralizer_le (show B ≤ E.map f from inf_le_right))
  obtain ⟨T, ht, ht'⟩ := common_sylow hG h B h2 A (A.map f) h1 h2'
  change Nat.card A = 32 at ha
  have hpt : P = T := sylow_unique hmax (A := A) (by omega) inf_le_right ht
  have hpt' : g • P = T :=
    sylow_unique hmax (A := A.map f) (by rw [card_map_of_injective hf, ha]; decide)
      (map_mono (show A ≤ P.toSubgroup from inf_le_right)) ht'
  exact Sylow.smul_eq_iff_mem_normalizer.mp (hpt'.trans hpt.symm)

private theorem full_normalizer (hG : Nat.card G = 20160) (h : Remaining G)
    (D : Subgroup G) [IsMulCommutative D] (hd : Nat.card D = 16)
    (P Q : Sylow 2 G) (hne : P ≠ Q) (hp : D ≤ P.toSubgroup) (hq : D ≤ Q.toSubgroup)
    (hmax : MaxIntersection G 16) : P.toSubgroup ≤ normalizer (D : Set G) := by
  let N := normalizer (D : Set G)
  let A := N ⊓ P.toSubgroup
  have hlt : 16 < Nat.card A := hd ▸ two_normalizer_larger hG P (by omega) hp
  have hd' := (card_dvd_of_le (show A ≤ P.toSubgroup from inf_le_right)).trans (two_size hG P).dvd
  have ht : ∀ n ∈ (64 : ℕ).divisors, 16 < n → n = 32 ∨ n = 64 := by decide +kernel
  rcases ht _ (Nat.mem_divisors.mpr ⟨hd', by decide⟩) hlt with ha | ha
  · have hnp := preserves_sylow hG h D hd P hp hmax ha
    have hle : N ⊓ Q.toSubgroup ≤ P.toSubgroup := by
      have hh : N ⊓ Q.toSubgroup ≤ Q.toSubgroup ⊓ normalizer (P : Set G) :=
        le_inf inf_le_right (inf_le_left.trans hnp)
      rw [Q.isPGroup'.inf_normalizer_sylow P] at hh
      exact hh.trans inf_le_right
    have hh := two_normalizer_larger hG Q (D := D) (by omega) hq
    rw [hd] at hh
    exact (hne (sylow_unique hmax hh hle inf_le_right)).elim
  · exact (eq_of_le_of_card_ge (show A ≤ P.toSubgroup from inf_le_right)
      (by rw [ha, two_size hG P])).ge.trans inf_le_left

theorem intersection_bound (hG : Nat.card G = 20160) (h : Remaining G) :
    MaxIntersection G 4 := by
  classical
  let : IsSimpleGroup G := h.1
  let : Fintype (Sylow 2 G) := Fintype.ofFinite _
  intro S T hst
  let F (v : Sylow 2 G × Sylow 2 G) :=
    Nat.card (v.1.toSubgroup ⊓ v.2.toSubgroup : Subgroup G)
  let U := (Finset.univ : Finset (Sylow 2 G × Sylow 2 G)).filter fun v => v.1 ≠ v.2
  obtain ⟨⟨P, Q⟩, hpq, hm⟩ := Finset.exists_max_image U F
    ⟨(S, T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩⟩
  have hne : P ≠ Q := (Finset.mem_filter.mp hpq).2
  let D := P.toSubgroup ⊓ Q.toSubgroup
  have hmax : MaxIntersection G (Nat.card D) :=
    fun R R' hn => hm (R, R') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  apply (hmax S T hst).trans
  by_contra! hlo
  have hd : Nat.card D < 64 := by
    by_contra! hge
    have he (R : Sylow 2 G) (hle : D ≤ R.toSubgroup) : D = R.toSubgroup :=
      eq_of_le_of_card_ge hle ((two_size hG R).le.trans hge)
    exact hne (Sylow.ext ((he P inf_le_left).symm.trans (he Q inf_le_right)))
  obtain ⟨h16, hcomm⟩ := maximal_large hG h D P Q hne inf_le_left inf_le_right hd hlo hmax
  rw [h16] at hmax
  have hp := full_normalizer hG h D h16 P Q hne inf_le_left inf_le_right hmax
  have hq := full_normalizer hG h D h16 Q P hne.symm inf_le_right inf_le_left hmax
  let N := normalizer (D : Set G)
  have hneN : N ≠ ⊤ := by
    intro he
    let : D.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D with he | he
    · rw [he, card_bot] at h16; contradiction
    · rw [he, card_top, hG] at h16; contradiction
  have hb := h.2.1 N hneN
  have h64 : 64 ∣ Nat.card N := (two_size hG P).symm.dvd.trans (card_dvd_of_le hp)
  have h320 := not_320 hG h N
  have hdiv : Nat.card N ∣ 20160 := N.card_subgroup_dvd_card.trans hG.dvd
  have hh := product_bound hp hq
  change Nat.card P * Nat.card Q ≤ Nat.card N * Nat.card D at hh
  rw [h16, two_size hG P, two_size hG Q] at hh
  have ht : ∀ n ∈ SeedThirteen.socleFactoredDivisors 20160, n ≤ 360 → 64 ∣ n →
      64 * 64 ≤ n * 16 → n = 320 := by decide +kernel
  rw [SeedThirteen.socleFactoredDivisors_eq] at ht
  exact h320 (ht _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) hb h64 hh)

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.intersection_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.intersection_bound

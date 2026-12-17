module

public import Erdos1160.CentralPrimeSubgroup
public import Erdos1160.ExponentTwoFreeGroupIndex
public import Erdos1160.ExponentTwoSingleStepChains
public import Erdos1160.FrattiniQuotientStructure
public import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Count descendants of marked quotient representatives

Every descendant of the same generator rank admits lifts of the fixed
marking. Its relation subgroup lies below the marked quotient's relation
subgroup, so only one relation-layer dimension is needed per quotient.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

private theorem exists_rank_preserving_quotient (d a t : ℕ) (hd : d ≤ a) (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ (a + t)) (hr : Group.rank G = d) :
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ a ∧ Group.rank Q = d ∧
      ∃ π : G →* Q, Function.Surjective π ∧ π.ker ≤ frattini G := by
  induction t generalizing G with
  | zero =>
    exact ⟨G, by simpa only [Nat.add_zero] using hG, hr, MonoidHom.id G, fun x => ⟨x, rfl⟩,
      MonoidHom.ker_id.le.trans bot_le⟩
  | succ t ih =>
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp : IsPGroup 2 G := IsPGroup.of_card hG
    have hprod := (frattini G).card_eq_card_quotient_mul_card_subgroup
    rw [card_frattini_quotient_two_pow_rank hp, hr, hG] at hprod
    have hPhi : Nat.card (frattini G) = 2 ^ (a + (t + 1) - d) := by
      have he : d + (a + (t + 1) - d) = a + (t + 1) := by omega
      rw [← he, pow_add] at hprod
      exact (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d) hprod).symm
    have heven : 2 ∣ Nat.card (frattini G) := by
      rw [hPhi]
      exact dvd_pow_self _ (by omega)
    obtain ⟨Z, hZcard, hZcenter, hZPhi⟩ := exists_central_prime_le_normal hp (frattini G) heven
    let : Z.Normal := normal_of_le_center hZcenter
    let q := QuotientGroup.mk' Z
    have hq := QuotientGroup.mk'_surjective Z
    let H := FiniteGrp.of (G ⧸ Z)
    have hH : Nat.card H = 2 ^ (a + t) := by
      have h := Z.card_eq_card_quotient_mul_card_subgroup
      rw [hG, hZcard, show a + (t + 1) = a + t + 1 by omega, pow_succ] at h
      exact (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h).symm
    have hrH : Group.rank H = d := (rank_eq_rank_quotient_of_le_frattini Z hZPhi).symm.trans hr
    obtain ⟨Q, hQ, hQr, p, hsur, hker⟩ := ih H hH hrH
    refine ⟨Q, hQ, hQr, p.comp q, hsur.comp hq, ?_⟩
    have hm := map_frattini_of_surjective_isPGroup_two hp q hq
    have hk : (p.comp q).ker ≤ ((frattini G).map q).comap q := by
      intro x hx
      change q x ∈ (frattini G).map q
      rw [hm]
      exact hker (show p (q x) = 1 from hx)
    rwa [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hZPhi] at hk

private theorem free_ker_le_exponentTwoLayer_of_rank {J : Type} [Finite J] {d a : ℕ}
    (hJ : Nat.card J = d) (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 2 ^ a) (hr : Group.rank Q = d)
    (q : FreeGroup J →* Q) (hq : Function.Surjective q) :
    q.ker ≤ exponentTwoLayer ⊤ := by
  let R := exponentTwoLayer (⊤ : Subgroup (FreeGroup J))
  have hp : IsPGroup 2 Q := IsPGroup.of_card hQ
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let p := e.toMonoidHom.comp ((QuotientGroup.mk' (frattini Q)).comp q)
  have hsur := e.surjective.comp ((QuotientGroup.mk'_surjective (frattini Q)).comp hq)
  have hsq (y : Multiplicative (Fin (Group.rank Q) → ZMod 2)) : y ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    change ((2 : ℕ) • y.toAdd) i = 0
    rw [two_nsmul]
    exact CharTwo.add_self_eq_zero _
  have hRp : R ≤ p.ker := exponentTwoLayer_top_le_ker p
    (fun _ _ => Commute.all _ _) (fun x => hsq (p x))
  have hi : p.ker.index = 2 ^ d := by
    rw [index_ker, MonoidHom.range_eq_top.mpr hsur, Subgroup.card_top]
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod, hr]
  let α : FreeGroup J ≃* FreeGroup (Fin d) :=
    FreeGroup.freeGroupCongr ((Finite.equivFin J).trans (finCongr hJ))
  have hindexR : R.index = 2 ^ d := by
    rw [← index_map_equiv R α]
    change ((exponentTwoLayer (⊤ : Subgroup (FreeGroup J))).map α.toMonoidHom).index = _
    have hmap : (exponentTwoLayer (⊤ : Subgroup (FreeGroup J))).map α.toMonoidHom =
        exponentTwoLayer ((⊤ : Subgroup (FreeGroup J)).map α.toMonoidHom) :=
      exponentTwoLayer_map _ α.toMonoidHom α.surjective
    have htop : (⊤ : Subgroup (FreeGroup J)).map α.toMonoidHom = ⊤ :=
      map_top_of_surjective α.toMonoidHom α.surjective
    rw [hmap, htop, exponentTwoLayer_freeGroup_index]
  have hR : R = p.ker := eq_of_index_dvd_index hRp (by rw [hi, hindexR])
  change q.ker ≤ R
  rw [hR]
  intro x hx
  change p x = 1
  have hqx : q x = 1 := hx
  simp [p, hqx]

private theorem fixed_quotient_rank_classes_le_relation_kernels {J : Type} {a t : ℕ}
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 2 ^ a)
    (q : FreeGroup J →* Q) (hq : Function.Surjective q)
    [Finite {N : Subgroup (FreeGroup J) // N.Normal ∧ N ≤ q.ker ∧ N.relIndex q.ker = 2 ^ t}] :
    gWith (fun G => ∃ π : G →* Q, Function.Surjective π ∧ π.ker ≤ frattini G) (2 ^ (a + t)) ≤
      Nat.card {N : Subgroup (FreeGroup J) // N.Normal ∧ N ≤ q.ker ∧ N.relIndex q.ker = 2 ^ t} := by
  classical
  let F := FreeGroup J
  let R := q.ker
  have hR : R.index = 2 ^ a := (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv).trans hQ
  let K := {N : Subgroup F // N.Normal ∧ N ≤ R ∧ N.relIndex R = 2 ^ t}
  let code (N : K) := by
    let : N.1.Normal := N.2.1
    have hindex : N.1.index = 2 ^ (a + t) := by
      rw [← relIndex_mul_index N.2.2.1, N.2.2.2, hR, pow_add, mul_comm]
    let : Finite (F ⧸ N.1) := Nat.finite_of_card_ne_zero (by
      change N.1.index ≠ 0
      rw [hindex]
      positivity)
    exact cls (FiniteGrp.of (F ⧸ N.1))
  have hcover : classesWith (fun G => ∃ π : G →* Q, Function.Surjective π ∧ π.ker ≤ frattini G)
      (2 ^ (a + t)) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, π, hπ, hker⟩, rfl⟩
    choose x hx using fun j : J => hπ (q (FreeGroup.of j))
    let f : F →* G := FreeGroup.lift x
    have hfπ : π.comp f = q := by
      apply FreeGroup.ext_hom
      intro j
      simpa [f] using hx j
    have htop : f.range.map π = ⊤ := by
      rw [← MonoidHom.range_comp, hfπ, MonoidHom.range_eq_top.mpr hq]
    have hgen : f.range ⊔ π.ker = ⊤ := by
      rw [← comap_map_eq, htop, comap_top]
    have hf : Function.Surjective f :=
      MonoidHom.range_eq_top.mp (frattini_nongenerating (top_unique (hgen ▸ sup_le_sup_left hker _)))
    have hfR : f.ker ≤ R := by
      intro x hx
      change q x = 1
      rw [← hfπ]
      change π (f x) = 1
      rw [show f x = 1 from hx, map_one]
    let e := QuotientGroup.quotientKerEquivOfSurjective f hf
    have hindex : f.ker.index = 2 ^ (a + t) := (Nat.card_congr e.toEquiv).trans hG
    have hrel : f.ker.relIndex R = 2 ^ t := by
      have h := relIndex_mul_index hfR
      rw [hR, hindex, pow_add, mul_comm (2 ^ a)] at h
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos a) h
    exact ⟨⟨f.ker, inferInstance, hfR, hrel⟩, (cls_eq_iff _ _).mpr ⟨e⟩⟩
  exact (Set.ncard_le_ncard hcover (Set.finite_range code)).trans
    (by simpa only [Nat.card_coe_set_eq] using Finite.card_range_le code)

/-- A family of fixed marked quotient representatives bounds all higher
orders of the same rank by their relation subgroup counts. -/
theorem fixed_rank_groups_le_marked_root_sum {I : Type*} [Fintype I] {d a t : ℕ}
    (hd : d ≤ a) (Q : I → FiniteGrp.{0}) (hQ : ∀ i, Nat.card (Q i) = 2 ^ a)
    (J : I → Type) [∀ i, Finite (J i)]
    (q : ∀ i, FreeGroup (J i) →* Q i) (hq : ∀ i, Function.Surjective (q i))
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ a → Group.rank G = d →
      ∃ i, Nonempty (G ≃* Q i)) :
    gWith (fun G => Group.rank G = d) (2 ^ (a + t)) ≤
      ∑ i, Nat.card {N : Subgroup (FreeGroup (J i)) //
        N.Normal ∧ N ≤ (q i).ker ∧ N.relIndex (q i).ker = 2 ^ t} := by
  let P (i : I) (G : FiniteGrp.{0}) := ∃ π : G →* Q i, Function.Surjective π ∧ π.ker ≤ frattini G
  refine (Higman.gWith_le_sum_of_order_cover P (fun G hG hr => ?_)).trans ?_
  · obtain ⟨K, hK, hKr, π, hπ, hker⟩ := exists_rank_preserving_quotient d a t hd G hG hr
    obtain ⟨i, ⟨e⟩⟩ := hcover K hK hKr
    exact ⟨i, e.toMonoidHom.comp π, e.surjective.comp hπ, by
      rwa [MonoidHom.ker_comp_of_injective _ _ e.injective]⟩
  · apply sum_le_sum
    intro i _
    have hR : (q i).ker.index = 2 ^ a :=
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (q i) (hq i)).toEquiv).trans (hQ i)
    let _ := finite_exponentTwoNormalKernels (q i).ker hR t
    exact fixed_quotient_rank_classes_le_relation_kernels (Q i) (hQ i) (q i) (hq i)

/-- The weighted descendant sum uses the certified relation-layer dimension
of each root and the Ganea growth bound at each index-two step. -/
theorem fixed_rank_groups_le_weighted_root_sum {I : Type*} [Fintype I] {d a t : ℕ}
    (hd : d ≤ a) (Q : I → FiniteGrp.{0}) (hQ : ∀ i, Nat.card (Q i) = 2 ^ a)
    (hQr : ∀ i, Group.rank (Q i) = d) (J : I → Type) [∀ i, Finite (J i)]
    (hJ : ∀ i, Nat.card (J i) = d)
    (q : ∀ i, FreeGroup (J i) →* Q i) (hq : ∀ i, Function.Surjective (q i))
    (μ : I → ℕ) (hμ : ∀ i, Module.finrank (ZMod 2) (ExponentTwoLayerSpace (q i).ker) ≤ μ i)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ a → Group.rank G = d →
      ∃ i, Nonempty (G ≃* Q i)) :
    gWith (fun G => Group.rank G = d) (2 ^ (a + t)) ≤
      ∑ i, 2 ^ (t * μ i + d * t.choose 2) := by
  refine (fixed_rank_groups_le_marked_root_sum hd Q hQ J q hq hcover).trans ?_
  apply sum_le_sum
  intro i _
  have hRi : (q i).ker.index = 2 ^ a :=
    (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (q i) (hq i)).toEquiv).trans (hQ i)
  have hPhi := free_ker_le_exponentTwoLayer_of_rank (hJ i) (Q i) (hQ i) (hQr i) (q i) (hq i)
  simpa only [hJ i] using card_exponentTwoNormalKernels_singleStep_le
    FreeGroup.of (FreeGroup.closure_range_of (J i)) (q i).ker hPhi hRi (μ i) (hμ i) t

end Erdos1160

/-- info: 'Erdos1160.fixed_rank_groups_le_marked_root_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.fixed_rank_groups_le_marked_root_sum

/-- info: 'Erdos1160.fixed_rank_groups_le_weighted_root_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.fixed_rank_groups_le_weighted_root_sum

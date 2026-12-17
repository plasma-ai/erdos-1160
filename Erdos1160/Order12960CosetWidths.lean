module

public import Erdos1160.Order12960PlaneOrbits
public import Erdos1160.Order12960FixedKernelIntersection
import Erdos1160.OddTwentyOneSmallSuborbit

/-! # Stabilizers of nonbase cosets in the index-forty action -/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order12960

local notation "A" => alternatingGroup (Fin 4)

def StabilizerWidthCases (i k w : ℕ) : Prop :=
  (i = 4 ∧ k = 81) ∨ (i = 9 ∧ k = 36 ∧ w = 9) ∨
  (i = 12 ∧ k = 27 ∧ w = 9) ∨ (i = 18 ∧ k = 18 ∧ w = 9) ∨
  (i = 27 ∧ k = 12) ∨ (i = 36 ∧ k = 9)

private theorem split_stabilizer_width_cases {N : Type} [CommGroup N] [Finite N]
    (hn : Nat.card N = 27) (ρ : A →* MulAut N) (hf : kleinFourFixedSubgroup ρ = ⊥)
    (K : Subgroup (N ⋊[ρ] A)) (hB : Nat.card (N ⋊[ρ] A) = 324)
    (hi : K.index ≤ 40) (hfull : K.comap SemidirectProduct.inl = ⊤ → Nat.card K = 81) :
    StabilizerWidthCases K.index (Nat.card K) (Nat.card (K.comap SemidirectProduct.inl)) := by
  let : Finite (N ⋊[ρ] A) := Nat.finite_of_card_ne_zero (by rw [hB]; decide)
  let ι : N →* N ⋊[ρ] A := SemidirectProduct.inl
  let π : (N ⋊[ρ] A) →* A := SemidirectProduct.rightHom
  let W := K.comap ι
  let f := π.comp K.subtype
  have hprod : Nat.card W * Nat.card f.range = Nat.card K := by
    let t : W ≃ f.ker :=
      { toFun := fun n => ⟨⟨ι n, n.property⟩, rfl⟩
        invFun := fun y => ⟨y.val.val.left, by
          have he : ι y.val.val.left = y.val.val := by
            apply SemidirectProduct.ext
            · rfl
            · exact (MonoidHom.mem_ker.mp y.property).symm
          exact he ▸ y.val.property⟩
        left_inv := fun _ => rfl
        right_inv := fun y => Subtype.ext (Subtype.ext (SemidirectProduct.ext rfl
          (MonoidHom.mem_ker.mp y.property).symm)) }
    rw [Nat.card_congr t]
    exact card_ker_mul_card_range f
  have hw := W.card_subgroup_dvd_card
  rw [hn] at hw
  have hj := f.range.card_subgroup_dvd_card
  have hA : Nat.card A = 12 := alternatingGroup.card_of_card_eq_four (by simp)
  rw [hA] at hj
  have hj6 : Nat.card f.range ≠ 6 := fun he => alternating_four_index_ne_two f.range (by
    rw [index_eq_card_div, hA, he])
  have hbig (hd : Nat.card W ∣ 9) (h12 : Nat.card f.range = 12) : Nat.card W = 1 := by
    have htop := f.range.eq_top_of_le_card (hA.trans h12.symm).le
    have hmap (a : A) : W.map (ρ a).toMonoidHom ≤ W := by
      rintro _ ⟨n, hn', rfl⟩
      obtain ⟨b, hb⟩ := (MonoidHom.range_eq_top.mp htop) a
      have hb' : b.val.right = a := hb
      have he : ι (ρ a n) = b.val * ι n * b.val⁻¹ := by
        apply (eq_mul_inv_iff_mul_eq).mpr
        apply SemidirectProduct.ext
        · simp [ι, hb', mul_comm]
        · simp [ι]
      change ι (ρ a n) ∈ K
      exact he ▸ K.mul_mem (K.mul_mem b.property hn') (K.inv_mem b.property)
    have ht := no_small_invariant_subgroup ρ hf W hd (fun a =>
      eq_of_le_of_card_ge (hmap a) (card_map_of_injective (ρ a).injective).ge)
    rw [ht, card_bot]
  have h27 (h : Nat.card W = 27) : Nat.card K = 81 := hfull
    (W.eq_top_of_le_card (hn.trans h.symm).le)
  have test : ∀ w ∈ (27 : ℕ).divisors, ∀ j ∈ (12 : ℕ).divisors, j ≠ 6 →
      (w ∣ 9 → j = 12 → w = 1) → (w = 27 → w*j = 81) → 324 / (w*j) ≤ 40 →
      StabilizerWidthCases (324 / (w*j)) (w*j) w := by unfold StabilizerWidthCases; decide +kernel
  have hidx : K.index = 324 / (Nat.card W * Nat.card f.range) := by rw [index_eq_card_div, hB, hprod]
  change StabilizerWidthCases K.index (Nat.card K) (Nat.card W)
  rw [hidx, ← hprod]
  exact test _ (Nat.mem_divisors.mpr ⟨hw, by decide⟩) _ (Nat.mem_divisors.mpr ⟨hj, by decide⟩)
    hj6 hbig (fun h => hprod.trans (h27 h)) (hidx ▸ hi)

theorem coset_stabilizer_width_cases {G N : Type} [Group G] [Finite G] [IsSimpleGroup G]
    [CommGroup N] [Finite N] (hg : Nat.card G = 12960) (H : Subgroup G) (hm : IsCoatom H)
    (hh : Nat.card H = 324) (hc : Nat.card (Sylow 3 H) = 4) (hn : Nat.card N = 27)
    (ρ : A →* MulAut N) (e : (N ⋊[ρ] A) ≃* H) (x : G ⧸ H) (hx : x ≠ ((1 : G) : G ⧸ H)) :
    let K := (stabilizer G x).comap (H.subtype.comp e.toMonoidHom)
    StabilizerWidthCases K.index (Nat.card K) (Nat.card (K.comap SemidirectProduct.inl)) := by
  let B := N ⋊[ρ] A
  let i := H.subtype.comp e.toMonoidHom
  let ι : N →* B := SemidirectProduct.inl
  let S := stabilizer G x
  let K := S.comap i
  let : Finite B := Finite.of_injective e e.injective
  let : MulAction B (G ⧸ H) := MulAction.compHom (G ⧸ H) i
  have h40 : Nat.card (G ⧸ H) = 40 := by rw [← H.index_eq_card, index_eq_card_div, hg, hh]
  have hi : K.index ≤ 40 := by
    change (stabilizer B x).index ≤ 40
    rw [index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer B x)]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq h40
  apply split_stabilizer_width_cases hn ρ (klein_fixed_eq_bot_of_maximal hg H hm hh hn ρ e)
    K ((Nat.card_congr e.toEquiv).trans hh) hi
  intro hfull
  have hnorm (T : Subgroup G) (ht : 1 < Nat.card T) (ht' : Nat.card T < 12960)
      (hle : H ≤ normalizer (T : Set G)) : normalizer (T : Set G) = H := by
    apply le_antisymm _ hle
    apply (isCoatom_iff_ge_of_le.mp hm).2 _ _ hle
    intro he
    let : T.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal T with hb | hb
    · simp [hb] at ht
    · simp [hb, hg] at ht'
  have hHnorm := hnorm H (by rw [hh]; decide) (by rw [hh]; decide) H.le_normalizer
  have hne : H ≠ S := by
    intro he
    apply hx (eq_one_coset_of_fixed_by_selfNormalizing H hHnorm x ?_)
    intro g
    change (g : G) • x = x
    exact mem_stabilizer_iff.mp (show (g : G) ∈ S from he ▸ g.property)
  obtain ⟨g, hbase⟩ := exists_smul_eq G ((1 : G) : G ⧸ H) x
  have hs : Nat.card S = 324 := by
    change Nat.card (stabilizer G x) = 324
    rw [← hbase, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient,
      card_map_of_injective (MulAut.conj g).injective, hh]
  let R' := ι.range.map e.toMonoidHom
  let R := R'.map H.subtype
  have hrange : ι.range.Normal := by
    change (SemidirectProduct.inl : N →* N ⋊[ρ] A).range.Normal
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hR' : R'.Normal := hrange.map _ e.surjective
  have hRle : R ≤ H := map_subtype_le _
  have hRN : H ≤ normalizer (R : Set G) := by
    apply (normal_subgroupOf_iff_le_normalizer hRle).mp
    change ((R'.map H.subtype).comap H.subtype).Normal
    rwa [comap_map_eq_self_of_injective H.subtype_injective]
  have hr : Nat.card R = 27 := by
    change Nat.card (R'.map H.subtype) = 27
    rw [card_map_of_injective H.subtype_injective, show R' = ι.range.map e.toMonoidHom from rfl,
      card_map_of_injective e.injective]
    exact (Nat.card_congr (MonoidHom.ofInjective (f := ι) SemidirectProduct.inl_injective).toEquiv).symm.trans hn
  have hRS : R ≤ S := by
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    exact (show n ∈ K.comap ι from hfull ▸ mem_top n)
  have hcap := overlap_card_of_kernel_le H S R hh hs hne hc hr
    (hnorm R (by rw [hr]; decide) (by rw [hr]; decide) hRN) hRS
  change Nat.card ((S.subgroupOf H).comap e.toMonoidHom) = 81
  rw [comap_equiv_eq_map_symm', card_map_of_injective e.symm.injective,
    ← card_map_of_injective (K := S.subgroupOf H) H.subtype_injective, subgroupOf_map_subtype,
    inf_comm]
  exact hcap

end Erdos1160.Order12960

/-- info: 'Erdos1160.Order12960.coset_stabilizer_width_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12960.coset_stabilizer_width_cases

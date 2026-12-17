module

public import Erdos1160.CentralPrimeSubgroup
public import Erdos1160.FrattiniQuotientStructure
public import Erdos1160.HigmanThirdLayerRankOneUnion
public import Erdos1160.RankTwoGroup
public import Erdos1160.TwoSmallRelationDrops

/-!
# Counting groups with two successive central Frattini quotients

The rank-four mixed-size chain bound counts groups with a central
elementary subgroup of order four in the Frattini subgroup of either the
group or a rank-preserving central quotient of index two.
-/

@[expose] public section

open Finset Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- A rank-preserving central quotient by an elementary subgroup of order `2^r`. -/
def HasCentralElementaryFrattiniQuotient (r : ℕ) (G H : FiniteGrp.{0}) : Prop :=
  ∃ q : G →* H, Function.Surjective q ∧ Nat.card q.ker = 2 ^ r ∧
    q.ker ≤ center G ∧ (∀ x ∈ q.ker, x ^ 2 = 1) ∧ q.ker ≤ frattini G

/-- A central elementary subgroup of the Frattini subgroup supplies one
step of the quotient chain. -/
theorem central_elementary_frattini_quotient_of_subgroup
    (G : FiniteGrp.{0}) (K : Subgroup G) (hZ : K ≤ center G) (r : ℕ)
    (hcard : Nat.card K = 2 ^ r) (hsq : ∀ x ∈ K, x ^ 2 = 1) (hΦ : K ≤ frattini G) :
    let : K.Normal := normal_of_le_center hZ
    HasCentralElementaryFrattiniQuotient r G (FiniteGrp.of (G ⧸ K)) := by
  let : K.Normal := normal_of_le_center hZ
  let Q := FiniteGrp.of (G ⧸ K)
  let q : G →* Q := QuotientGroup.mk' K
  have hq : q.ker = K := QuotientGroup.ker_mk' K
  refine ⟨q, QuotientGroup.mk'_surjective K, ?_⟩
  rw [hq]
  exact ⟨hcard, hZ, hsq, hΦ⟩

private theorem layer_le_ker_of_central_elementary_image
    {U V : Type*} [Group U] [Group V] (f : U →* V) (M : Subgroup U)
    (hcent : M.map f ≤ center V) (hsq : ∀ z ∈ M.map f, z ^ 2 = 1) :
    exponentTwoLayer M ≤ f.ker := by
  apply sup_le
  · apply commutator_le.mpr
    intro x hx y _
    change f ⁅x, y⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_center_iff.mp (hcent (mem_map_of_mem f hx)) (f y)).symm
  · apply normalClosure_le_normal
    rintro _ ⟨x, hx, rfl⟩
    change f (x ^ 2) = 1
    rw [map_pow]
    exact hsq (f x) (mem_map_of_mem f hx)

private theorem map_le_ker_of_le_comp_ker {U V W : Type*} [Group U] [Group V] [Group W]
    (f : U →* V) (g : V →* W) {M : Subgroup U} (h : M ≤ (g.comp f).ker) :
    M.map f ≤ g.ker := by
  rintro _ ⟨x, hx, rfl⟩
  exact h hx

private theorem rank_four_fixed_root_chain_count (r s : ℕ)
    (Q : FiniteGrp.{0}) (q : FreeGroup (Fin 4) →* Q) (hq : Function.Surjective q)
    (hindex : q.ker.index = 64) :
    gWith (fun G => ∃ H : FiniteGrp.{0}, HasCentralElementaryFrattiniQuotient s G H ∧
      HasCentralElementaryFrattiniQuotient r H Q) 512 ≤
      Nat.card (ExponentTwoLayerChains [r, s] q.ker) := by
  classical
  let F := FreeGroup (Fin 4)
  let R := q.ker
  let Pred := fun G : FiniteGrp.{0} => ∃ H : FiniteGrp.{0},
    HasCentralElementaryFrattiniQuotient s G H ∧ HasCentralElementaryFrattiniQuotient r H Q
  let : R.FiniteIndex := ⟨hindex ▸ by decide⟩
  let : Finite (ExponentTwoLayerChains [r, s] R) := finite_exponentTwoLayerChains [r, s] R
  let code (c : ExponentTwoLayerChains [r, s] R) := by
    let N := c.2.1.1.1
    let : N.Normal := exponentTwoIntermediate_normal _ c.2.1.1
    have hrel : N.relIndex R = 2 ^ (r + s) := by
      rw [← relIndex_mul_relIndex N c.1.1.1 R c.2.1.1.2.2 c.1.1.2.2, c.2.1.2, c.1.2, pow_add, mul_comm]
    have hind : N.index = 2 ^ (r + s) * 64 := by
      rw [← relIndex_mul_index (c.2.1.1.2.2.trans c.1.1.2.2), hrel, hindex]
    let : Finite (F ⧸ N) := Nat.finite_of_card_ne_zero
      (show N.index ≠ 0 by rw [hind]; positivity)
    exact cls (FiniteGrp.of (F ⧸ N))
  have hcover : classesWith Pred 512 ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, H, hp, hπ⟩, rfl⟩
    obtain ⟨p, hp, hpcard, hpcent, hpsq, hpΦ⟩ := hp
    obtain ⟨π, hπ, hπcard, hπcent, hπsq, hπΦ⟩ := hπ
    let ρ := π.comp p
    have hρ : Function.Surjective ρ := hπ.comp hp
    have hρΦ : ρ.ker ≤ frattini G := by
      have hm := map_frattini_of_surjective_isPGroup_two
        (IsPGroup.of_card (n := 9) hG) p hp
      have hk : ρ.ker ≤ ((frattini G).map p).comap p := by
        intro x hx
        change p x ∈ (frattini G).map p
        rw [hm]
        exact hπΦ (show π (p x) = 1 from hx)
      rwa [comap_map_eq, sup_eq_left.mpr hpΦ] at hk
    choose x hx using fun i : Fin 4 => hρ (q (FreeGroup.of i))
    let f : F →* G := FreeGroup.lift x
    have hfρ : ρ.comp f = q := by
      apply FreeGroup.ext_hom
      intro j
      simpa [f] using hx j
    have htop : f.range.map ρ = ⊤ := by
      rw [← MonoidHom.range_comp, hfρ, MonoidHom.range_eq_top.mpr hq]
    have hgen : f.range ⊔ ρ.ker = ⊤ := by
      rw [← comap_map_eq, htop, comap_top]
    have hf : Function.Surjective f :=
      MonoidHom.range_eq_top.mp (frattini_nongenerating (top_unique (hgen ▸ sup_le_sup_left hρΦ _)))
    let M := (p.comp f).ker
    let N := f.ker
    have hNM : N ≤ M := by
      intro a ha
      change p (f a) = 1
      rw [show f a = 1 from ha, map_one]
    have hMR : M ≤ R := by
      intro a ha
      change q a = 1
      rw [← hfρ]
      change π (p (f a)) = 1
      rw [show p (f a) = 1 from ha, map_one]
    have hmapM : M.map f = p.ker := by
      change (p.ker.comap f).map f = p.ker
      exact map_comap_eq_self_of_surjective hf _
    have hmapR : R.map (p.comp f) = π.ker := by
      have hcomp : π.comp (p.comp f) = q := hfρ
      change q.ker.map (p.comp f) = _
      rw [← hcomp]
      change (π.ker.comap (p.comp f)).map (p.comp f) = _
      have hpf : Function.Surjective (p.comp f) := hp.comp hf
      exact map_comap_eq_self_of_surjective hpf _
    have hMrel : M.relIndex R = 2 ^ r := by
      change (p.comp f).ker.relIndex R = _
      rw [relIndex_ker, hmapR, hπcard]
    have hNrel : N.relIndex M = 2 ^ s := by
      change f.ker.relIndex M = _
      rw [relIndex_ker, hmapM, hpcard]
    have hRM : exponentTwoLayer R ≤ M := by
      change exponentTwoLayer R ≤ (p.comp f).ker
      apply layer_le_ker_of_central_elementary_image
      · rwa [hmapR]
      · simpa only [hmapR] using hπsq
    have hMN : exponentTwoLayer M ≤ N := by
      change exponentTwoLayer M ≤ f.ker
      apply layer_le_ker_of_central_elementary_image
      · rwa [hmapM]
      · simpa only [hmapM] using hpsq
    let chain : ExponentTwoLayerChains [r, s] R :=
      ⟨⟨⟨M, hRM, hMR⟩, hMrel⟩, ⟨⟨⟨N, hMN, hNM⟩, hNrel⟩, PUnit.unit⟩⟩
    have e := QuotientGroup.quotientKerEquivOfSurjective f hf
    exact ⟨chain, (cls_eq_iff _ _).2 ⟨e⟩⟩
  exact (Set.ncard_le_ncard hcover (Set.finite_range code)).trans
    (by simpa only [Nat.card_coe_set_eq] using Finite.card_range_le code)

/-- For a fixed marked order-64 quotient, the order-512 groups reached by a
central binary quotient followed by an elementary order-four quotient use
at most `3 * mu + 6` coefficient bits. -/
theorem rank_four_fixed_root_one_two_count
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 64) (q : FreeGroup (Fin 4) →* Q)
    (hq : Function.Surjective q) (hPhi : q.ker ≤ exponentTwoLayer ⊤) (mu : ℕ)
    (hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace q.ker) ≤ mu) :
    gWith (fun G => ∃ H : FiniteGrp.{0}, HasCentralElementaryFrattiniQuotient 2 G H ∧
      HasCentralElementaryFrattiniQuotient 1 H Q) 512 ≤ 2 ^ (3 * mu + 6) := by
  have hindex : q.ker.index = 64 :=
    (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv).trans hQ
  let : q.ker.FiniteIndex := ⟨hindex ▸ by decide⟩
  exact (rank_four_fixed_root_chain_count 1 2 Q q hq hindex).trans
    (card_rank_four_one_two_relation_drops_le FreeGroup.of (FreeGroup.closure_range_of _) _ hPhi mu hmu)

/-- For the same marked quotient, the opposite order of the two central
quotients uses the same coefficient allowance. -/
theorem rank_four_fixed_root_two_one_count
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 64) (q : FreeGroup (Fin 4) →* Q)
    (hq : Function.Surjective q) (hPhi : q.ker ≤ exponentTwoLayer ⊤) (mu : ℕ)
    (hμ₂ : 2 ≤ mu) (hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace q.ker) ≤ mu) :
    gWith (fun G => ∃ H : FiniteGrp.{0}, HasCentralElementaryFrattiniQuotient 1 G H ∧
      HasCentralElementaryFrattiniQuotient 2 H Q) 512 ≤ 2 ^ (3 * mu + 6) := by
  have hindex : q.ker.index = 64 :=
    (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv).trans hQ
  let : q.ker.FiniteIndex := ⟨hindex ▸ by decide⟩
  exact (rank_four_fixed_root_chain_count 2 1 Q q hq hindex).trans
    (card_rank_four_two_one_relation_drops_le FreeGroup.of (FreeGroup.closure_range_of _) _ hPhi mu hμ₂ hmu)

end Erdos1160

/-- info: 'Erdos1160.rank_four_fixed_root_one_two_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_four_fixed_root_one_two_count

/-- info: 'Erdos1160.rank_four_fixed_root_two_one_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_four_fixed_root_two_one_count

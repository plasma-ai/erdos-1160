module

public import Erdos1160.NormalSolvableHall
public import Erdos1160.OddHallQuotientCatalog

import all Erdos1160.PrimeCubeQuotientCover
import all Erdos1160.PrimeSquareQuotientCover

/-!
# Core-free groups with a normal solvable odd Hall subgroup

The normal Sylow two-core contains the binary part of the centralizer of
an odd normal Hall subgroup. When the core is trivial, the complement acts
faithfully. Its images in a fixed Sylow automorphism subgroup are counted
by generator tuples of length equal to the binary exponent.
-/

@[expose] public section

open CategoryTheory MulAction

namespace Erdos1160

local instance coreFreeNormalSolvableHallPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem centralizer_le_odd_hall_of_trivial_sylow_core
    {G : Type} [Group G] [Finite G] {u q : ℕ} (hG : Nat.card G = 2 ^ u * q)
    (hq : Odd q) (H : Subgroup G) [H.Normal] (hH : Nat.card H = q)
    (hidx : H.index = 2 ^ u) (hcore : ∀ P : Sylow 2 G, P.normalCore = ⊥) :
    Subgroup.centralizer (H : Set G) ≤ H := by
  let C := Subgroup.centralizer (H : Set G)
  let φ : G →* MulAut H := MulAut.conjNormal
  have hC : φ.ker = C := conjNormal_ker_eq_centralizer H
  let : C.Normal := hC ▸ φ.normal_ker
  have hinf (P : Sylow 2 G) : C ⊓ (P : Subgroup G) = ⊥ := by
    let K := C ⊓ (P : Subgroup G)
    have hPcard : Nat.card P = 2 ^ u :=
      (sylow_card_index_of_card_eq_prime_pow_mul P hG hq.not_two_dvd_nat).1
    have hcomp : H.IsComplement' (P : Subgroup G) :=
      Subgroup.isComplement'_of_coprime (by rw [hH, hPcard, hG, mul_comm])
        (by rw [hH, hPcard]; exact hq.coprime_two_right.pow_right u)
    have hPn : (P : Subgroup G) ≤ Subgroup.normalizer (K : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer_inf (H := C) (K := (P : Subgroup G))).mp
        (by infer_instance)
    have hHcomm : H ≤ Subgroup.centralizer (K : Set G) :=
      Subgroup.le_centralizer_iff.mp (show K ≤ Subgroup.centralizer (H : Set G) from inf_le_left)
    have hHn := hHcomm.trans (Subgroup.centralizer_le_normalizer (K : Set G))
    let : K.Normal := Subgroup.normalizer_eq_top_iff.mp
      (top_unique (hcomp.sup_eq_top ▸ sup_le hHn hPn))
    exact le_bot_iff.mp ((Subgroup.normal_le_normalCore.mpr
      (show K ≤ (P : Subgroup G) from inf_le_right)).trans_eq (hcore P))
  have hCodd : Odd (Nat.card C) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 h
    have hxG : orderOf (x : G) = 2 := (Subgroup.orderOf_coe x).trans hx
    have hp : IsPGroup 2 (Subgroup.zpowers (x : G)) := IsPGroup.of_card (n := 1) (by
      rw [Nat.card_zpowers, hxG, pow_one])
    obtain ⟨P, hP⟩ := hp.exists_le_sylow
    have hmem : (x : G) ∈ C ⊓ (P : Subgroup G) :=
      ⟨x.property, hP (Subgroup.mem_zpowers _)⟩
    rw [hinf P, Subgroup.mem_bot] at hmem
    rw [hmem, orderOf_one] at hxG
    contradiction
  let π := QuotientGroup.mk' H
  have hd₂ : Nat.card (C.map π) ∣ 2 ^ u := by
    rw [← hidx, H.index_eq_card]
    exact (C.map π).card_subgroup_dvd_card
  have hcard : Nat.card (C.map π) = 1 :=
    Nat.eq_one_of_dvd_coprimes (hCodd.coprime_two_right.pow_right u) (C.card_map_dvd π) hd₂
  have hle : C ≤ π.ker := (Subgroup.map_eq_bot_iff C).mp ((C.map π).eq_bot_of_card_eq hcard)
  rwa [QuotientGroup.ker_mk' H] at hle

/-- A trivial Sylow two-core removes the separate count for the binary
complement when the normal odd Hall subgroup is solvable. -/
theorem gWith_coreFree_normal_solvable_hall_le {u q : ℕ} (hq : Odd q) :
    gWith (fun G => (∀ P : Sylow 2 G, P.normalCore = ⊥) ∧ HasNormalSolvable q G)
        (2 ^ u * q) ≤
      gWith (fun H => Group.IsSolvable H) q * q ^ (2 * u) := by
  classical
  let C := classesWith (fun H => Group.IsSolvable H) q
  let : Fintype C := (classesWith_finite _ q).fintype
  let A (c : C) : FiniteGrp.{0} := c.property.choose
  have hA (c : C) : Nat.card (A c) = q := c.property.choose_spec.1.1
  have hsol (c : C) : Group.IsSolvable (A c) := c.property.choose_spec.1.2
  have hcls (c : C) : cls (A c) = c.val := c.property.choose_spec.2
  let (c : C) : Finite (MulAut (A c)) := Finite.of_injective
    (fun e : MulAut (A c) => (e : A c → A c)) DFunLike.coe_injective
  let S (c : C) : Sylow 2 (MulAut (A c)) := default
  let Seq := Σ c : C, Fin u → S c
  let model (t : Seq) := cls (oddHallCatalogModel (S t.1) (Subgroup.closure (Set.range t.2)))
  have hcover : classesWith
      (fun G => (∀ P : Sylow 2 G, P.normalCore = ⊥) ∧ HasNormalSolvable q G)
      (2 ^ u * q) ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hcore, H, hHn, hHsol, hH⟩, rfl⟩
    let : H.Normal := hHn
    let B := FiniteGrp.of H
    let c : C := ⟨cls B, B, ⟨hH, hHsol⟩, rfl⟩
    obtain ⟨eH⟩ := (cls_eq_iff B (A c)).mp (hcls c).symm
    have hidx : H.index = 2 ^ u := by
      have h := H.card_mul_index
      rw [hH, hG, mul_comm (2 ^ u) q] at h
      exact Nat.mul_left_cancel hq.pos h
    have hcop : (Nat.card H).Coprime H.index := by
      rw [hH, hidx]
      exact hq.coprime_two_right.pow_right u
    have hcent := centralizer_le_odd_hall_of_trivial_sylow_core hG hq H hH hidx hcore
    obtain ⟨L, hL, he⟩ := exists_faithful_complement_in_sylow H hidx hcop hcent eH (S c)
    obtain ⟨t, ht⟩ := exists_tuple_subgroup_of_rank_le L (rank_le_of_card_two_pow L hL)
    refine ⟨⟨c, t⟩, ?_⟩
    change cls (oddHallCatalogModel (S c) (Subgroup.closure (Set.range t))) = cls G
    rw [ht]
    exact ((cls_eq_iff G _).mpr he).symm
  have hS (c : C) : Nat.card (S c) ≤ q ^ 2 := by
    let : Group.IsSolvable (A c) := hsol c
    simpa only [hA c] using card_sylow_two_mulAut_odd_solvable_le ((hA c).symm ▸ hq) (S c)
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card Seq := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ c : C, Nat.card (Fin u → S c) := Nat.card_sigma
    _ ≤ ∑ _ : C, (q ^ 2) ^ u := by
      apply Finset.sum_le_sum
      intro c _
      rw [Nat.card_fun, Nat.card_fin]
      exact Nat.pow_le_pow_left (hS c) u
    _ = _ := by
      rw [pow_mul]
      change (∑ _ : C, (q ^ 2) ^ u) = Nat.card C * (q ^ 2) ^ u
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
        Nat.cast_id]

end Erdos1160

/-- info: 'Erdos1160.gWith_coreFree_normal_solvable_hall_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_coreFree_normal_solvable_hall_le

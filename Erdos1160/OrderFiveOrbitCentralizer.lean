module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.OrderThreeHundredTwentyCentralizer
public import Erdos1160.FiveSylowFrattini

import all Erdos1160.OrderThreeHundredTwentyCentralizer
import Mathlib.Tactic.IntervalCases

/-!
# A centralizer bound from an orbit in the binary Frattini quotient

An order-five automorphism has a moved orbit that generates at least four
binary coordinates. A commuting automorphism is determined by its value
at the orbit seed and on lifts of generators modulo those coordinates.
-/

@[expose] public section

namespace Erdos1160

local instance orderFiveOrbitPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance orderFiveOrbitPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem four_le_rank_of_order_five {N : Type*} [Group N] [Finite N]
    (hN : IsPGroup 2 N) (a : MulAut N) (ha : orderOf a = 5) : 4 ≤ Group.rank N := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hp : IsPGroup 5 (Subgroup.zpowers a) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, ha, pow_one])
  obtain ⟨R, hR⟩ := hp.exists_le_sylow
  have hle := Subgroup.card_le_of_le hR
  rw [Nat.card_zpowers, ha] at hle
  have h := card_sylow_five_mulAut_of_isPGroup_two_le hN R
  by_contra hsmall
  have hz : Group.rank N / 4 = 0 := by omega
  rw [hz, Nat.mul_zero, pow_zero] at h
  omega

private theorem image_frattini_order_five {N : Type*} [Group N] [Finite N]
    (hN : IsPGroup 2 N) (a : MulAut N) (ha : orderOf a = 5) :
    orderOf (frattiniQuotientMulAut N a) = 5 := by
  apply orderOf_eq_prime
  · rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
  · intro he
    let x : (frattiniQuotientMulAut N).ker := ⟨a, he⟩
    have hx : x ≠ 1 := fun h => by
      have ha1 : a = 1 := congrArg Subtype.val h
      simp [ha1] at ha
    have h := (isPGroup_ker_frattiniQuotientMulAut N hN).dvd_orderOf hx
    rw [← Subgroup.orderOf_coe, show (x : MulAut N) = a from rfl, ha] at h
    norm_num at h

private theorem exists_order_five_orbit_and_lifts {N : Type*} [Group N] [Finite N]
    (hN : IsPGroup 2 N) (a : MulAut N) (ha : orderOf a = 5) :
    ∃ (x : N) (S : Finset N), S.card ≤ Group.rank N - 4 ∧
      Subgroup.closure (Set.range (fun i : ℕ => (a ^ i) x) ∪ (S : Set N)) = ⊤ := by
  classical
  let Q := N ⧸ frattini N
  let q : N →* Q := QuotientGroup.mk' (frattini N)
  let α := frattiniQuotientMulAut N a
  have hα : orderOf α = 5 := image_frattini_order_five hN a ha
  obtain ⟨v, hv⟩ : ∃ v : Q, α v ≠ v := by
    by_contra! h
    have h₁ : α = 1 := MulEquiv.ext h
    simp [h₁] at hα
  let W := Subgroup.closure (Set.range fun i : ℕ => (α ^ i) v)
  obtain ⟨β, hβ, _⟩ := order_five_orbit_closure_action hα hv
  have hQ : IsPGroup 2 Q := hN.to_quotient (frattini N)
  have hW : IsPGroup 2 W := hQ.to_subgroup W
  obtain ⟨w, hw⟩ := hW.exists_card_eq
  have hrank : 4 ≤ w := (four_le_rank_of_order_five hW β hβ).trans
    (rank_le_of_card_two_pow W hw)
  obtain ⟨b⟩ := frattini_binary_coordinates hN
  let : IsMulCommutative Q := ⟨⟨fun x y => b.injective (by
    rw [map_mul, map_mul, mul_comm])⟩⟩
  let U := Q ⧸ W
  let p : Q →* U := QuotientGroup.mk' W
  have hcard := W.card_mul_index
  rw [W.index_eq_card, hw, card_frattini_quotient_two_pow_rank hN] at hcard
  have hwle : w ≤ Group.rank N := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ⟨Nat.card U, hcard.symm⟩
  have hU : Nat.card U = 2 ^ (Group.rank N - w) := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < (2 : ℕ)) w) ?_
    rw [hcard, ← pow_add, Nat.add_sub_of_le hwle]
  obtain ⟨T, hTcard, hT⟩ := Group.rank_spec U
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (frattini N) v
  have hsurg : Function.Surjective (p.comp q) :=
    (QuotientGroup.mk'_surjective W).comp (QuotientGroup.mk'_surjective (frattini N))
  choose s hs using fun t : T => hsurg (t : U)
  let S := Finset.univ.image s
  let A := Set.range (fun i : ℕ => (a ^ i) x)
  let B := Subgroup.closure (A ∪ (S : Set N))
  let C := B.map q
  have hp : C.map p = ⊤ := by
    apply top_unique
    rw [Subgroup.map_map, ← hT, Subgroup.closure_le]
    intro t ht
    exact ⟨s ⟨t, ht⟩, Subgroup.subset_closure (Or.inr
      (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩)), hs ⟨t, ht⟩⟩
  have hWC : W ≤ C := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨(a ^ i) x, Subgroup.subset_closure (Or.inl ⟨i, rfl⟩), ?_⟩
    change QuotientGroup.mk ((a ^ i) x) = (α ^ i) v
    rw [← frattiniQuotientMulAut_apply_mk, map_pow]
    exact congrArg (fun y => (α ^ i) y) hx
  have hC : C = ⊤ := by
    have he := congrArg (Subgroup.comap p) hp
    change (C.map (QuotientGroup.mk' W)).comap (QuotientGroup.mk' W) = _ at he
    rw [QuotientGroup.comap_map_mk', sup_of_le_right hWC, Subgroup.comap_top] at he
    exact he
  have hB : B = ⊤ := by
    apply frattini_nongenerating
    rw [sup_comm, ← QuotientGroup.comap_map_mk' (frattini N)]
    change C.comap q = ⊤
    rw [hC, Subgroup.comap_top]
  have hSr : S.card ≤ Group.rank U := by
    simpa only [Finset.card_univ, Fintype.card_coe, hTcard] using
      (Finset.card_image_le (f := s) (s := Finset.univ))
  exact ⟨x, S, hSr.trans ((rank_le_of_card_two_pow U hU).trans (by omega)), hB⟩

/-- One seed of an order-five orbit supplies at least four generating
coordinates, reducing the number of independent images in its centralizer. -/
theorem card_centralizer_order_five_mulAut_le_power_rank {N : Type*} [Group N] [Finite N]
    (hN : IsPGroup 2 N) (a : MulAut N) (ha : orderOf a = 5) :
    Nat.card (Subgroup.centralizer ({a} : Set (MulAut N))) ≤
      Nat.card N ^ (Group.rank N - 4 + 1) := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  obtain ⟨x, S, hS, hgen⟩ := exists_order_five_orbit_and_lifts hN a ha
  let C := Subgroup.centralizer ({a} : Set (MulAut N))
  let encode (c : C) : N × (S → N) := (c.val x, fun y => c.val y)
  have hinj : Function.Injective encode := by
    intro c d he
    have hx := congrArg Prod.fst he
    have hS' := congrArg Prod.snd he
    have hc : Commute c.val a := Subgroup.mem_centralizer_singleton_iff.mp c.property
    have hd : Commute d.val a := Subgroup.mem_centralizer_singleton_iff.mp d.property
    have hcd : c.val.toMonoidHom = d.val.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      rintro y (⟨i, rfl⟩ | hy)
      · change c.val ((a ^ i) x) = d.val ((a ^ i) x)
        calc
          _ = (a ^ i) (c.val x) := DFunLike.congr_fun (hc.pow_right i).eq x
          _ = (a ^ i) (d.val x) := congrArg (fun z => (a ^ i) z) hx
          _ = _ := DFunLike.congr_fun (hd.pow_right i).symm.eq x
      · exact congrFun hS' ⟨y, hy⟩
    exact Subtype.ext (MulEquiv.ext fun y => DFunLike.congr_fun hcd y)
  calc
    _ ≤ Nat.card (N × (S → N)) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card N ^ (S.card + 1) := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := ↥S),
        Fintype.card_coe, pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right Nat.card_pos (by omega)

/-- A nontrivial order-five action on a binary kernel of order at most
128 fixes at most one sixteenth of the kernel. -/
theorem card_fixed_order_five_mulAut_le_small_power {N : Type*} [Group N] [Finite N]
    {k : ℕ} (hN : Nat.card N = 2 ^ k) (hk : k ≤ 7) (a : MulAut N) (ha : orderOf a = 5) :
    Nat.card {x : N // a x = x} ≤ 2 ^ (k - 4) := by
  let A := Subgroup.zpowers a
  let F := orderFiveFixedSubgroup a
  have hA : IsPGroup 5 A := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, ha, pow_one])
  have hNp : IsPGroup 2 N := IsPGroup.of_card hN
  have hproper : F ≠ ⊤ := by
    intro hF
    have he : a = 1 := MulEquiv.ext fun x => (mem_orderFiveFixedSubgroup_iff a x).mp
      (show x ∈ F from hF.symm ▸ Subgroup.mem_top _)
    simp [he] at ha
  have hlt : Nat.card F < Nat.card N := lt_of_not_ge fun h => hproper (F.eq_top_of_le_card h)
  obtain ⟨j, hj⟩ := (hNp.to_subgroup F).exists_card_eq
  have hmod := hA.card_modEq_card_fixedPoints N
  change Nat.card N % 5 = Nat.card F % 5 at hmod
  rw [hN, hj] at hlt hmod
  have hjk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hlt
  have hgap : j ≤ k - 4 := by interval_cases k <;> interval_cases j <;> norm_num at *
  rw [← Nat.card_congr (Equiv.subtypeEquivRight (fun x => mem_orderFiveFixedSubgroup_iff a x))]
  change Nat.card F ≤ _
  rw [hj]
  exact Nat.pow_le_pow_right (by decide) hgap

/-- info: 'Erdos1160.card_centralizer_order_five_mulAut_le_power_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_centralizer_order_five_mulAut_le_power_rank

end Erdos1160

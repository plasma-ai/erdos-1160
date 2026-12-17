module

public import Erdos1160.Order20480FixedGenerators
import all Erdos1160.OrderFiveOrbitCentralizer
import all Erdos1160.OrderThreeHundredTwentyCentralizer
import Erdos1160.NormalAbelianHallCount

/-! # Centralizers of five-rotations on binary kernels of order 2048 -/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order20480

local instance order20480CentralizerFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem large_fixed_generators {N : Type*} [Group N] [Finite N]
    (hg : Nat.card N = 2048) (a : MulAut N) (ha : orderOf a = 5) (hF : Nat.card (Fixed a) = 128) :
    ∃ (x : N) (S : Finset N), S.card ≤ Group.rank N - 4 ∧ (∀ y ∈ S, y ∈ Fixed a) ∧
      Subgroup.closure (Set.range (fun i : ℕ => (a ^ i) x) ∪ (S : Set N)) = ⊤ := by
  classical
  have hN : IsPGroup 2 N := IsPGroup.of_card (n := 11) hg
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
  have hxout : x ∉ Fixed a := by
    intro hfx
    apply hv
    rw [← hx]
    exact congrArg q ((mem_orderFiveFixedSubgroup_iff a x).mp hfx)
  have hgen := one_orbit hg a ha hF x hxout
  have hzero : (closure (orbit (zpowers a) x)).map (p.comp q) = ⊥ := by
    apply (Subgroup.map_eq_bot_iff _).mpr
    rw [closure_le,five_orbit_range]
    rintro _ ⟨i,rfl⟩
    apply (QuotientGroup.eq_one_iff (N := W) _).mpr
    change QuotientGroup.mk ((a ^ i) x) ∈ W
    rw [← frattiniQuotientMulAut_apply_mk,map_pow]
    exact subset_closure ⟨i,congrArg (fun y => (α ^ i) y) hx.symm⟩
  have hsur := congrArg (Subgroup.map (p.comp q)) hgen
  rw [adjoinOrbit,Subgroup.map_sup,hzero,sup_bot_eq,map_top_of_surjective _ hsurg] at hsur
  have hsF (u : U) : ∃ g : N, g ∈ Fixed a ∧ (p.comp q) g = u :=
    (show u ∈ (Fixed a).map (p.comp q) from hsur ▸ mem_top u)
  choose s hsf hs using fun t : T => hsF (t : U)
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
  refine ⟨x,S,hSr.trans ((rank_le_of_card_two_pow U hU).trans (by omega)),?_,hB⟩
  intro y hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  exact hsf j

variable {N : Type*} [Group N] [Finite N]

private abbrev Central (a : MulAut N) := centralizer ({a} : Set (MulAut N))

omit [Finite N] in
private theorem preserves_fixed (a : MulAut N) (c : Central a) (y : N) (hy : y ∈ Fixed a) :
    c.val y ∈ Fixed a := by
  have hc : Commute c.val a := mem_centralizer_singleton_iff.mp c.property
  apply (mem_orderFiveFixedSubgroup_iff _ _).mpr
  have he := DFunLike.congr_fun hc.symm.eq y
  change a (c.val y) = c.val (a y) at he
  rw [he,(mem_orderFiveFixedSubgroup_iff _ _).mp hy]

private theorem orbit_le_equalizer (a : MulAut N) (c d : Central a) (x : N)
    (hx : c.val x = d.val x) :
    closure (orbit (zpowers a) x) ≤ c.val.toMonoidHom.eqLocus d.val.toMonoidHom := by
  rw [closure_le,five_orbit_range]
  rintro _ ⟨i,rfl⟩
  have hc : Commute c.val a := mem_centralizer_singleton_iff.mp c.property
  have hd : Commute d.val a := mem_centralizer_singleton_iff.mp d.property
  change c.val ((a ^ i) x) = d.val ((a ^ i) x)
  exact (DFunLike.congr_fun (hc.pow_right i).eq x).trans
    ((congrArg (fun z => (a ^ i) z) hx).trans (DFunLike.congr_fun (hd.pow_right i).symm.eq x))

private theorem small_fixed_centralizer (hg : Nat.card N = 2048) (a : MulAut N)
    (ha : orderOf a = 5) (hF : Nat.card (Fixed a) = 8) :
    Nat.card (Central a) ≤ 2048 ^ 2 * 8 ^ 3 := by
  classical
  obtain ⟨x,y,hxy⟩ := two_orbits hg a ha hF
  let F := Fixed a
  let : Finite (F →* F) := Finite.of_injective (fun f : F →* F => (f : F → F)) DFunLike.coe_injective
  let f (c : Central a) : F →* F :=
    (c.val.toMonoidHom.comp F.subtype).codRestrict F (fun z => preserves_fixed a c z z.property)
  let code (c : Central a) := ((c.val x,c.val y),f c)
  have hi : Function.Injective code := by
    intro c d he
    let J := c.val.toMonoidHom.eqLocus d.val.toMonoidHom
    have hle : adjoinOrbit a (adjoinOrbit a F x) y ≤ J := by
      apply sup_le _ (orbit_le_equalizer a c d y (congrArg (fun z => z.1.2) he))
      apply sup_le _ (orbit_le_equalizer a c d x (congrArg (fun z => z.1.1) he))
      intro t ht
      exact congrArg (fun z => ((z.2 ⟨t,ht⟩ : F) : N)) he
    rw [hxy] at hle
    exact Subtype.ext (MulEquiv.ext fun u => hle (mem_top u))
  have hr := rank_le_of_card_two_pow F (a := 3) hF
  have hh : Nat.card (F →* F) ≤ 8 ^ 3 :=
    (card_monoidHom_le_pow_rank (P := F) (Q := F)).trans (hF ▸ Nat.pow_le_pow_right Nat.card_pos hr)
  calc
    _ ≤ Nat.card ((N × N) × (F →* F)) := Nat.card_le_card_of_injective code hi
    _ ≤ _ := by rw [Nat.card_prod,Nat.card_prod,hg,pow_two]; exact Nat.mul_le_mul_left _ hh

private theorem large_fixed_centralizer (hg : Nat.card N = 2048) (a : MulAut N)
    (ha : orderOf a = 5) (hF : Nat.card (Fixed a) = 128) :
    Nat.card (Central a) ≤ 2048 * 128 ^ (Group.rank N - 4) := by
  classical
  obtain ⟨x,S,hS,hfix,hgen⟩ := large_fixed_generators hg a ha hF
  let F := Fixed a
  let code (c : Central a) : N × (S → F) :=
    (c.val x,fun y => ⟨c.val y, preserves_fixed a c y (hfix y y.property)⟩)
  have hi : Function.Injective code := by
    intro c d he
    let J := c.val.toMonoidHom.eqLocus d.val.toMonoidHom
    have hle : closure (Set.range (fun i : ℕ => (a ^ i) x) ∪ (S : Set N)) ≤ J := by
      rw [closure_le]
      intro y hy
      rcases hy with h | h
      · rw [← five_orbit_range] at h
        exact orbit_le_equalizer a c d x (congrArg Prod.fst he) (subset_closure h)
      · exact congrArg (fun z : N × (S → F) => ((z.2 ⟨y,h⟩ : F) : N)) he
    rw [hgen] at hle
    exact Subtype.ext (MulEquiv.ext fun u => hle (mem_top u))
  calc
    _ ≤ Nat.card (N × (S → F)) := Nat.card_le_card_of_injective code hi
    _ ≤ _ := by
      rw [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := S),Fintype.card_coe,hg,hF]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hS)

theorem centralizer_cap (hg : Nat.card N = 2048) (a : MulAut N) (ha : orderOf a = 5) :
    Nat.card (centralizer ({a} : Set (MulAut N))) ≤
      max (2048 ^ 2 * 8 ^ 3) (2048 * 128 ^ (Group.rank N - 4)) := by
  rcases fixed_card_cases hg a ha with h | h
  · exact (small_fixed_centralizer hg a ha h).trans (le_max_left _ _)
  · exact (large_fixed_centralizer hg a ha h).trans (le_max_right _ _)

end Erdos1160.Order20480

/-- info: 'Erdos1160.Order20480.centralizer_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20480.centralizer_cap

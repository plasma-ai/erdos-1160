module

public import Erdos1160.ExponentTwoLayerBranching

/-!
# Saving generators in a relative relation layer

For a binary central extension, the relative square and commutators
generate the new layer. Any of these elements that vanish in the
elementary cover can be left out of the dimension bound.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

private theorem join_singleton_eq_top_of_index_two (R N : Subgroup G)
    (hindex : N.relIndex R = 2) (z : R) (hz : (z : G) ∉ N) :
    closure (Set.range (fun _ : Unit => z)) ⊔ N.subgroupOf R = ⊤ := by
  let S := closure (Set.range (fun _ : Unit => z)) ⊔ N.subgroupOf R
  have hSN : N.subgroupOf R ≤ S := le_sup_right
  have hzL : z ∈ closure (Set.range (fun _ : Unit => z)) := subset_closure ⟨(), rfl⟩
  have hSz : z ∈ S := (show closure (Set.range (fun _ : Unit => z)) ≤ S from le_sup_left) hzL
  have hN : (N.subgroupOf R).index = 2 := hindex
  have hdvd : S.index ∣ 2 := hN ▸ index_dvd_of_le hSN
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
  · exact index_eq_one.mp h
  · let : S.FiniteIndex := ⟨h ▸ by decide⟩
    have heq : N.subgroupOf R = S := eq_of_index_dvd_index hSN (by rw [hN, h])
    have hzN : z ∈ N.subgroupOf R := heq.symm ▸ hSz
    exact False.elim (hz hzN)

/-- Select only those relative square and commutator generators that can
survive modulo the new exponent-two layer. -/
theorem exponentTwoLayer_finrank_drop_le_of_relative_generator_cover
    [Group.FG G] {R N : Subgroup G} [R.Normal] [N.Normal] [N.FiniteIndex]
    {ι : Type*} [Finite ι] (x : ι → G) (hx : closure (Set.range x) = ⊤)
    (hNR : N ≤ R) (hRN : exponentTwoLayer R ≤ N)
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (hindex : N.relIndex R = 2) (z : R) (hz : (z : G) ∉ N)
    (keep : Finset (Option ι))
    (hcover : ∀ j, QuotientGroup.mk' (exponentTwoLayer N)
      (exponentTwoLayerGenerator x (fun _ : Unit => z) ((), j)) ∈
      closure (Set.range fun k : keep => QuotientGroup.mk' (exponentTwoLayer N)
        (exponentTwoLayerGenerator x (fun _ : Unit => z) ((), k.val)))) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace N) + 1 ≤
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) + keep.card := by
  classical
  let : R.FiniteIndex := finiteIndex_of_le hNR
  let : Finite (G ⧸ exponentTwoLayer N) := finite_exponentTwoLayer_quotient N
  let q := QuotientGroup.mk' (exponentTwoLayer N)
  let U := R.map q
  let C := N.map q
  let T := exponentTwoLayer U
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hk : q.ker = exponentTwoLayer N := QuotientGroup.ker_mk' _
  have hkN : q.ker ≤ N := hk.symm ▸ exponentTwoLayer_le N
  have hkR : q.ker ≤ R := hkN.trans hNR
  have hkT : q.ker ≤ exponentTwoLayer R := hk.symm ▸ exponentTwoLayer_mono hNR
  have hTC : T ≤ C := by
    change exponentTwoLayer (R.map q) ≤ N.map q
    rw [← exponentTwoLayer_map R q hq]
    exact map_mono hRN
  have hCU : C ≤ U := map_mono hNR
  have hC : C ≤ center (G ⧸ exponentTwoLayer N) := exponentTwoLayer_quotient_central N
  have hC₂ : ∀ a ∈ C, a ^ 2 = 1 := fun _ ha => exponentTwoLayer_quotient_square N ha
  have hPhi' : U ≤ exponentTwoLayer ⊤ := by
    have h := map_mono (f := q) hPhi
    rwa [exponentTwoLayer_map ⊤ q hq, map_top_of_surjective q hq] at h
  let qR : R →* U := (q.comp R.subtype).codRestrict U (fun r => mem_map_of_mem q r.property)
  have hqR : Function.Surjective qR := by
    intro r
    obtain ⟨g, hg, he⟩ := r.property
    exact ⟨⟨g, hg⟩, Subtype.ext he⟩
  have hqx : closure (Set.range (q ∘ x)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, hx, map_top_of_surjective q hq]
  have hqN : (N.subgroupOf R).map qR = C.subgroupOf U := by
    ext a
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact mem_map_of_mem q hn
    · intro ha
      change (a : G ⧸ exponentTwoLayer N) ∈ N.map q at ha
      obtain ⟨n, hn, he⟩ := ha
      exact ⟨⟨n, hNR hn⟩, hn, Subtype.ext he⟩
  let zU (_ : Unit) := qR z
  have hzU : closure (Set.range zU) ⊔ C.subgroupOf U = ⊤ := by
    change closure (Set.range (qR ∘ fun _ : Unit => z)) ⊔ C.subgroupOf U = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, ← hqN, ← Subgroup.map_sup,
      join_singleton_eq_top_of_index_two R N hindex z hz, map_top_of_surjective qR hqR]
  let v (j : keep) := q (exponentTwoLayerGenerator x (fun _ : Unit => z) ((), j.val))
  have he (j : Option ι) :
      exponentTwoLayerGenerator (q ∘ x) zU ((), j) =
        q (exponentTwoLayerGenerator x (fun _ : Unit => z) ((), j)) := by
    cases j with
    | none =>
      change q (z : G) ^ 2 = q ((z : G) ^ 2)
      exact (map_pow q _ _).symm
    | some i =>
      change ⁅q (z : G), q (x i)⁆ = q ⁅(z : G), x i⁆
      exact (map_commutatorElement q _ _).symm
  have hTv : T = closure (Set.range v) := by
    have ht := exponentTwoLayer_eq_closure (q ∘ x) zU hC hC₂ hTC hPhi' hqx hzU
    change T = _ at ht
    rw [ht]
    apply le_antisymm
    · rw [closure_le]
      rintro _ ⟨⟨_, j⟩, rfl⟩
      rw [he]
      exact hcover j
    · rw [closure_le]
      rintro _ ⟨j, rfl⟩
      exact subset_closure ⟨((), j.val), he j.val⟩
  have hT : Nat.card T ≤ 2 ^ keep.card := by
    rw [hTv, ← Fintype.card_coe keep, ← Nat.card_eq_fintype_card]
    have hsub : closure (Set.range v) ≤ C := hTv ▸ hTC
    exact card_closure_range_le_two_pow v (hsub.trans hC) (fun a ha => hC₂ a (hsub ha))
  have hCr : C.relIndex U = 2 := by
    change (N.map q).relIndex (R.map q) = _
    rwa [relIndex_map_map, sup_eq_left.mpr hkN, sup_eq_left.mpr hkR]
  have hTr : T.relIndex U = (exponentTwoLayer R).relIndex R := by
    change (exponentTwoLayer (R.map q)).relIndex (R.map q) = _
    rw [← exponentTwoLayer_map R q hq, relIndex_map_map,
      sup_eq_left.mpr hkT, sup_eq_left.mpr hkR]
  have hCcard : Nat.card C = (exponentTwoLayer N).relIndex N :=
    (((congrArg (fun S : Subgroup G => S.relIndex N) hk).symm).trans (relIndex_ker N q)).symm
  have hleft := C.relIndex_mul_card U
  have hright := T.relIndex_mul_card U
  rw [inf_of_le_left hCU, hCr, hCcard, exponentTwoLayer_relIndex] at hleft
  rw [inf_of_le_left (hTC.trans hCU), hTr, exponentTwoLayer_relIndex] at hright
  have hh := hleft.trans_le (hright.symm.trans_le (Nat.mul_le_mul_left _ hT))
  change 2 ^ 1 * 2 ^ Module.finrank (ZMod 2) (ExponentTwoLayerSpace N) ≤
    2 ^ Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) * 2 ^ keep.card at hh
  rw [← pow_add, ← pow_add] at hh
  have h' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  omega

/-- If the omitted relative generators are trivial in the elementary cover,
only the retained generators contribute to growth. -/
theorem exponentTwoLayer_finrank_drop_le_of_relative_generator_set
    [Group.FG G] {R N : Subgroup G} [R.Normal] [N.Normal] [N.FiniteIndex]
    {ι : Type*} [Finite ι] (x : ι → G) (hx : closure (Set.range x) = ⊤)
    (hNR : N ≤ R) (hRN : exponentTwoLayer R ≤ N)
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (hindex : N.relIndex R = 2) (z : R) (hz : (z : G) ∉ N)
    (keep : Finset (Option ι))
    (hvanish : ∀ j ∉ keep, exponentTwoLayerGenerator x (fun _ : Unit => z) ((), j) ∈
      exponentTwoLayer N) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace N) + 1 ≤
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) + keep.card := by
  classical
  apply exponentTwoLayer_finrank_drop_le_of_relative_generator_cover x hx hNR hRN hPhi hindex z hz keep
  intro j
  by_cases hj : j ∈ keep
  · exact subset_closure ⟨⟨j, hj⟩, rfl⟩
  · have hk : exponentTwoLayerGenerator x (fun _ : Unit => z) ((), j) ∈
        (QuotientGroup.mk' (exponentTwoLayer N)).ker := by
      rw [QuotientGroup.ker_mk']
      exact hvanish j hj
    rw [MonoidHom.mem_ker.mp hk]
    exact one_mem _

/-- Two killed commutator coordinates lower the rank-four relative growth
from four to two. -/
theorem exponentTwoLayer_rank_four_growth_le_two_of_killed_commutators
    [Group.FG G] {R N : Subgroup G} [R.Normal] [N.Normal] [N.FiniteIndex]
    (x : Fin 4 → G) (hx : closure (Set.range x) = ⊤)
    (hNR : N ≤ R) (hRN : exponentTwoLayer R ≤ N)
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (hindex : N.relIndex R = 2) (z : R) (hz : (z : G) ∉ N)
    (i j : Fin 4) (hij : i ≠ j)
    (hi : ⁅(z : G), x i⁆ ∈ exponentTwoLayer N)
    (hj : ⁅(z : G), x j⁆ ∈ exponentTwoLayer N) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace N) ≤
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) + 2 := by
  let keep := (Finset.univ.erase (some i)).erase (some j)
  have hk : keep.card = 3 := by
    have hji : some j ≠ some i := fun h => hij (Option.some.inj h).symm
    rw [Finset.card_erase_of_mem (by simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using hji),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide +kernel
  have h := exponentTwoLayer_finrank_drop_le_of_relative_generator_set x hx hNR hRN hPhi hindex z hz keep
    (by
      intro a ha
      by_cases hja : a = some j
      · subst a
        exact hj
      · have hia : a = some i := by simpa [keep, hja] using ha
        subst a
        exact hi)
  rw [hk] at h
  omega

end Erdos1160

/-- info: 'Erdos1160.exponentTwoLayer_rank_four_growth_le_two_of_killed_commutators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exponentTwoLayer_rank_four_growth_le_two_of_killed_commutators

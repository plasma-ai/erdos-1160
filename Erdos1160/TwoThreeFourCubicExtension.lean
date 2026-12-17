module

public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.TwoThreeFourPresentation

/-!
# Comparing triangle extensions with one cubic defect

The paired generators in the product of two extensions normalize a diagonal
copy of the kernel when their actions agree. Modulo that copy, they generate
a group satisfying the triangle relations.
-/

@[expose] public section

namespace Erdos1160

private theorem surjective_of_extension_generators
    {N E Q D : Type*} [Group N] [Group E] [Group Q] [Group D]
    (S : GroupExtension N E Q) (f : D →* E) {x y : E}
    (hk : S.inl.range ≤ f.range) (hx : x ∈ f.range) (hy : y ∈ f.range)
    (hgen : Subgroup.closure ({S.rightHom x, S.rightHom y} : Set Q) = ⊤) :
    Function.Surjective f := by
  have hmap : f.range.map S.rightHom = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨Subgroup.mem_map_of_mem _ hx, Subgroup.mem_map_of_mem _ hy⟩
  have hc := Subgroup.comap_map_eq_self (S.range_inl_eq_ker_rightHom ▸ hk)
  rw [hmap, Subgroup.comap_top] at hc
  exact MonoidHom.range_eq_top.mp hc.symm

/-- Two extensions of order `24 * Nat.card N` agree up to isomorphism when
their lifts have matching actions on `N`, matching cubes, and trivial
square and product fourth power. -/
theorem mulEquiv_of_same_triangle_cubic_data
    {N E E' Q : Type*} [Group N] [Finite N] [Group E] [Finite E] [Group E'] [Finite E']
    [Group Q] (S : GroupExtension N E Q) (T : GroupExtension N E' Q)
    (hE : Nat.card E = Nat.card N * 24) (hE' : Nat.card E' = Nat.card N * 24)
    {x y : E} {x' y' : E'} (c : N)
    (hgen : Subgroup.closure ({S.rightHom x, S.rightHom y} : Set Q) = ⊤)
    (hgen' : Subgroup.closure ({T.rightHom x', T.rightHom y'} : Set Q) = ⊤)
    (hax : S.conjAct x = T.conjAct x') (hay : S.conjAct y = T.conjAct y')
    (hxx : x ^ 2 = 1) (hxx' : x' ^ 2 = 1)
    (hyy : y ^ 3 = S.inl c) (hyy' : y' ^ 3 = T.inl c)
    (hxy : (x * y) ^ 4 = 1) (hxy' : (x' * y') ^ 4 = 1) :
    Nonempty (E ≃* E') := by
  let j := S.inl.prod T.inl
  let K := j.range
  let u : E × E' := (x, x')
  let v : E × E' := (y, y')
  let L := Subgroup.closure ({u, v} : Set (E × E'))
  let D := K ⊔ L
  have hKD : K ≤ D := le_sup_left
  have hu : u ∈ L := Subgroup.subset_closure (by simp)
  have hv : v ∈ L := Subgroup.subset_closure (by simp)
  have hnormal {a : E} {b : E'} (h : S.conjAct a = T.conjAct b) :
      (a, b) ∈ Subgroup.normalizer (K : Set (E × E')) := by
    apply Subgroup.mem_normalizer_fintype
    rintro _ ⟨n, rfl⟩
    refine ⟨S.conjAct a n, Prod.ext ?_ ?_⟩
    · exact S.inl_conjAct_comm
    · change T.inl (S.conjAct a n) = b * T.inl n * b⁻¹
      rw [h, T.inl_conjAct_comm]
  have hDn : D ≤ Subgroup.normalizer (K : Set (E × E')) := by
    refine sup_le Subgroup.le_normalizer ?_
    rw [Subgroup.closure_le]
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hnormal hax, hnormal hay⟩
  let K' := K.subgroupOf D
  let : K'.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hKD).mpr hDn
  let q := QuotientGroup.mk' K'
  let u' : D := ⟨u, (show L ≤ D from le_sup_right) hu⟩
  let v' : D := ⟨v, (show L ≤ D from le_sup_right) hv⟩
  let H := Subgroup.closure ({q u', q v'} : Set (D ⧸ K'))
  have hgenD : H = ⊤ := by
    have hm : (H.comap q).map D.subtype = D := by
      refine le_antisymm (fun _ ⟨z, _, hz⟩ => hz ▸ z.property) (sup_le ?_ ?_)
      · intro z hz
        let z' : D := ⟨z, hKD hz⟩
        refine ⟨z', ?_, rfl⟩
        change q z' ∈ H
        have hqz : q z' = 1 := (QuotientGroup.eq_one_iff (N := K') z').mpr hz
        rw [hqz]
        exact H.one_mem
      · rw [Subgroup.closure_le]
        rw [Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨⟨u', Subgroup.subset_closure (by simp), rfl⟩,
          ⟨v', Subgroup.subset_closure (by simp), rfl⟩⟩
    have hc : H.comap q = ⊤ := Subgroup.map_injective D.subtype_injective
      (hm.trans (D.range_subtype.symm.trans (Subgroup.map_top D.subtype).symm))
    exact Subgroup.comap_injective (QuotientGroup.mk'_surjective K')
      (hc.trans (Subgroup.comap_top q).symm)
  have hqu : q u' ^ 2 = 1 := by
    rw [← map_pow, show u' ^ 2 = 1 from Subtype.ext (Prod.ext hxx hxx'), map_one]
  have hqv : q v' ^ 3 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (N := K') _).mpr ⟨c, Prod.ext hyy.symm hyy'.symm⟩
  have hquv : (q u' * q v') ^ 4 = 1 := by
    rw [← map_mul, ← map_pow,
      show (u' * v') ^ 4 = 1 from Subtype.ext (Prod.ext hxy hxy'), map_one]
  have hQ := (finite_and_card_le_of_two_three_four (q u') (q v') hqu hqv hquv hgenD).2
  have hK : Nat.card K' ≤ Nat.card N := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKD).toEquiv]
    exact Nat.card_le_card_of_surjective j.rangeRestrict j.rangeRestrict_surjective
  have hD : Nat.card D ≤ Nat.card N * 24 := by
    rw [← K'.card_mul_index, K'.index_eq_card]
    exact Nat.mul_le_mul hK hQ
  let f := (MonoidHom.fst E E').comp D.subtype
  let f' := (MonoidHom.snd E E').comp D.subtype
  have hf : Function.Surjective f := by
    refine surjective_of_extension_generators S f ?_ ⟨u', rfl⟩ ⟨v', rfl⟩ hgen
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨j n, hKD ⟨n, rfl⟩⟩, rfl⟩
  have hf' : Function.Surjective f' := by
    refine surjective_of_extension_generators T f' ?_ ⟨u', rfl⟩ ⟨v', rfl⟩ hgen'
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨j n, hKD ⟨n, rfl⟩⟩, rfl⟩
  have he := Nat.le_antisymm (hD.trans_eq hE.symm) (Nat.card_le_card_of_surjective f hf)
  have he' := he.trans (hE.trans hE'.symm)
  let e := MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hf, he⟩)
  let e' := MulEquiv.ofBijective f' ((Nat.bijective_iff_surjective_and_card f').mpr ⟨hf', he'⟩)
  exact ⟨e.symm.trans e'⟩

end Erdos1160

/-- info: 'Erdos1160.mulEquiv_of_same_triangle_cubic_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mulEquiv_of_same_triangle_cubic_data

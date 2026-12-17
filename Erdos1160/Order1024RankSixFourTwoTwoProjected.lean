module

public import Erdos1160.RankFiveFourTwoTwoNormalizedActions
public import Erdos1160.RankFiveMixedSixteenProjectedRows
public import Erdos1160.RankSixMixedSixteenProjectedChart
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.ElementaryFrattiniSquareAction
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RankSevenFrattiniAction
import Mathlib.Tactic.Abel
import all Erdos1160.RankFiveFourTwoTwoProjectedActionCover
import all Erdos1160.RankFiveFourTwoTwoProjectedSurjectivity
import all Erdos1160.RankFiveFourTwoTwoShearMarking

/-!
# Rank-six projected actions on the mixed abelian Frattini group

The existing eighty markings for the normalized action image also serve
for six generators. The last lift is taken in the action kernel.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₆" => RankSixBinaryQuotient
local notation "W" => MixedSixteenPlane

local instance rankSixProjectedFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance rankSixProjectedDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

private theorem rank_six_projected_action_square_one {P : Type*} [Group P]
    (S : GroupExtension N₁₆ P Q₆) (x : P) : S.conjAct x ^ 2 = 1 := by
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, ← map_pow,
    rankSixBinaryQuotient_square, map_one]

/-- A nontrivially acting plane admits a marked shear after a change of
kernel coordinates. This change preserves the Frattini kernel. -/
private theorem exists_rank_six_four_two_two_shear_marking {P : Type} [Group P]
    (S : GroupExtension N₁₆ P Q₆) (hΦ : S.inl.range = frattini P)
    (hproj : ∃ (x : P) (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis), S.conjAct x = mixedSixteenFullAut d b c T ∧
      T ≠ mixedSixteenPlaneIdentity) :
    ∃ (S' : GroupExtension N₁₆ P Q₆), S'.inl.range = frattini P ∧
      ∃ (x : P) (d : ZMod 2) (b c : W), S'.conjAct x = mixedSixteenFullAut d b c mixedSixteenPlaneShear := by
  obtain ⟨x, d, b, c, T, hx, hT⟩ := hproj
  have hsq := rank_six_projected_action_square_one S x
  rw [hx] at hsq
  obtain ⟨U, hU⟩ := mixedSixteenLinearMap_shear_normalize T hT (plane_square_one d b c T hsq)
  let u : MulAut N₁₆ := mixedSixteenFullAut 0 0 0 U
  let S' := changeKernel u.symm S
  have hΦ' : S'.inl.range = frattini P :=
    S'.range_inl_eq_ker_rightHom.trans (S.range_inl_eq_ker_rightHom.symm.trans hΦ)
  obtain ⟨e, f, g, V, hnew⟩ := mixed_sixteen_automorphism_coordinates (S'.conjAct x)
  have he (y : W) : mixedSixteenLinearMap V (mixedSixteenLinearMap U y) =
      mixedSixteenLinearMap mixedSixteenPlaneShear (mixedSixteenLinearMap U y) := by
    have h := congrArg (fun a : N₁₆ => a.toAdd.2) (projected_changeKernel_conjAct_apply S u x (planeEmbed y))
    change (S'.conjAct x (u (planeEmbed y))).toAdd.2 = (u (S.conjAct x (planeEmbed y))).toAdd.2 at h
    simp only [hnew, hx, u, mixedSixteenFullAut_second, mixedSixteenFullAut_parity,
      planeEmbed_snd, planeEmbed_parity, zero_smul, smul_zero, add_zero] at h
    exact h.trans (hU y)
  have hV : V = mixedSixteenPlaneShear := by
    apply mixedSixteenLinearMap_injective_in_basis
    funext y
    obtain ⟨z, rfl⟩ := (mixedSixteenLinearMap_bijective U).2 y
    exact he z
  exact ⟨S', hΦ', x, e, f, g, hnew.trans (congrArg (mixedSixteenFullAut e f g) hV)⟩

/-- In the marked shear coordinates every lift action has only the four
entries of the normalized binary matrix. -/
private theorem rank_six_four_two_two_actions_of_shear_marking {P : Type*} [Group P]
    (S : GroupExtension N₁₆ P Q₆) (y : P) (e : ZMod 2) (f g : W)
    (hy : S.conjAct y = mixedSixteenFullAut e f g mixedSixteenPlaneShear) (x : P) :
    ∃ d b c T, S.conjAct x = mixedSixteenFullAut d b c T ∧
      b 0 = 0 ∧ c 1 = 0 ∧ (T = mixedSixteenPlaneIdentity ∨ T = mixedSixteenPlaneShear) := by
  obtain ⟨d, b, c, T, hx⟩ := mixed_sixteen_automorphism_coordinates (S.conjAct x)
  have hcomm : Commute (S.conjAct x) (S.conjAct y) := by
    simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
    exact (Commute.all _ _).map S.quotientActionOfCommKernel
  rw [hx, hy] at hcomm
  have hT := mixedSixteenLinearMap_commuting_shear T
    (plane_commute d e b c f g T mixedSixteenPlaneShear hcomm)
  rcases hT with rfl | rfl
  · obtain ⟨hb, hc⟩ := mixedSixteenFullAut_commuting_shear_rows d e b c f g hcomm
    exact ⟨d, b, c, _, hx, hb, hc, Or.inl rfl⟩
  · have hsq := rank_six_projected_action_square_one S x
    rw [hx] at hsq
    obtain ⟨hb, hc⟩ := mixedSixteenFullAut_shear_involution_rows d b c hsq
    exact ⟨d, b, c, _, hx, hb, hc, Or.inr rfl⟩

private theorem rank_six_mixed_projected_character_has_nontrivial_square {P : Type*}
    [Group P] [Finite P] (hp : IsPGroup 2 P) (S : GroupExtension N₁₆ P Q₆)
    (hΦ : S.inl.range = frattini P) (χ : N₁₆ →* Multiplicative (ZMod 2))
    (hχ : ∃ a, χ a ≠ 1) (hinv : ∀ x a, χ (S.conjAct x a) = χ a) :
    ∃ (x : P) (a : N₁₆), x ^ 2 = S.inl a ∧ χ a ≠ 1 := by
  by_contra! h
  let K := χ.ker.map S.inl
  let : K.Normal := ⟨fun _ hb x => by
    obtain ⟨a, ha, rfl⟩ := hb
    rw [← S.inl_conjAct_comm]
    apply Subgroup.mem_map_of_mem
    exact MonoidHom.mem_ker.mpr ((hinv x a).trans (MonoidHom.mem_ker.mp ha))⟩
  have hs (x : P) : x ^ 2 ∈ K := by
    have hx : x ^ 2 ∈ S.rightHom.ker := by
      rw [MonoidHom.mem_ker, map_pow, rankSixBinaryQuotient_square]
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hx)
    rw [← ha]
    exact Subgroup.mem_map_of_mem S.inl (MonoidHom.mem_ker.mpr (h x a ha.symm))
  have hle := frattini_le_normal_of_squares_mem hp K hs
  rw [← hΦ] at hle
  obtain ⟨a, ha⟩ := hχ
  obtain ⟨b, hb, hba⟩ := hle (show S.inl a ∈ S.inl.range from ⟨a, rfl⟩)
  exact ha (S.inl_injective hba ▸ MonoidHom.mem_ker.mp hb)

private noncomputable def rankSixMixedNormalizedActionSet {P : Type*} [Group P]
    (S : GroupExtension N₁₆ P Q₆) (α : Fin 16 → MulAut N₁₆) : Finset (Fin 16) :=
  open Classical in Finset.univ.filter fun i => ∃ x : P, S.conjAct x = α i

private theorem mem_rankSixMixedNormalizedActionSet {P : Type*} [Group P]
    (S : GroupExtension N₁₆ P Q₆) (α : Fin 16 → MulAut N₁₆) (i : Fin 16) :
    i ∈ rankSixMixedNormalizedActionSet S α ↔ ∃ x : P, S.conjAct x = α i := by
  classical
  simp [rankSixMixedNormalizedActionSet]

/-- If the projected action is nonzero, the two bottom coefficients are
both available in the normalized action image. -/
private theorem rank_six_mixed_normalized_action_bottom_surjective {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension N₁₆ P Q₆) (hΦ : S.inl.range = frattini P)
    (α : Fin 16 → MulAut N₁₆) (hzero : α 0 = 1)
    (hmul : ∀ i j, α (i ^^^ j) = α i * α j)
    (hcover : ∀ x : P, ∃ i, S.conjAct x = α i)
    (hnonzero : ∃ i ∈ rankSixMixedNormalizedActionSet S α, mixedNormalizedActionBottom i ≠ 0)
    (hline : ∀ i a, mixedNormalizedLine (α i a) =
      mixedNormalizedLine a + mixedNormalizedRead (mixedNormalizedActionBottom i) a)
    (hparity : ∀ i a, inversionSixteenParity (α i a) = inversionSixteenParity a)
    (hother : ∀ i a, mixedNormalizedOther (α i a) = mixedNormalizedOther a) :
    (rankSixMixedNormalizedActionSet S α).image mixedNormalizedActionBottom = Finset.univ := by
  let H := rankSixMixedNormalizedActionSet S α
  let B := H.image mixedNormalizedActionBottom
  have hH (i : Fin 16) : i ∈ H ↔ ∃ x : P, S.conjAct x = α i :=
    mem_rankSixMixedNormalizedActionSet S α i
  have h0 : (0 : Fin 4) ∈ B := by
    apply Finset.mem_image.mpr
    refine ⟨0, (hH 0).mpr ⟨1, ?_⟩, rfl⟩
    rw [map_one, hzero]
  have hclosed (a : Fin 4) (ha : a ∈ B) (b : Fin 4) (hb : b ∈ B) : a ^^^ b ∈ B := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x, hx⟩ := (hH i).mp hi
    obtain ⟨y, hy⟩ := (hH j).mp hj
    refine Finset.mem_image.mpr ⟨i ^^^ j, (hH _).mpr ⟨x * y, ?_⟩, mixedNormalizedActionBottom_xor i j⟩
    rw [map_mul, hx, hy, hmul]
  obtain ⟨iY, hiY, hiYne⟩ := hnonzero
  have hnonempty : ∃ b ∈ B, b ≠ 0 := ⟨_, Finset.mem_image_of_mem _ hiY, hiYne⟩
  rcases binaryPair_subset_cases B h0 hclosed hnonempty with hfull | ⟨b, hb, hB⟩
  · exact hfull
  · exfalso
    have hBinvar (x : P) (a : N₁₆) : mixedNormalizedReadChar b (S.conjAct x a) =
        mixedNormalizedReadChar b a := by
      obtain ⟨i, hi⟩ := hcover x
      rw [hi]
      apply Multiplicative.toAdd.injective
      change mixedNormalizedRead b (α i a) = mixedNormalizedRead b a
      simp only [mixedNormalizedRead, hparity, hother]
    obtain ⟨x, a, ha, hχa⟩ := rank_six_mixed_projected_character_has_nontrivial_square
      hp S hΦ (mixedNormalizedReadChar b) (mixedNormalizedRead_nontrivial b hb) hBinvar
    have hreadA : mixedNormalizedRead b a ≠ 0 := by
      intro h
      exact hχa (Multiplicative.toAdd.injective h)
    obtain ⟨iX, hiX⟩ := hcover x
    have hiX0 : mixedNormalizedActionBottom iX = 0 := by
      have hm := Finset.mem_image_of_mem mixedNormalizedActionBottom ((hH iX).mpr ⟨x, hiX⟩)
      change mixedNormalizedActionBottom iX ∈ B at hm
      rw [hB, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hz | he
      · exact hz
      · have hfix := congrArg mixedNormalizedLine (fixed_square_of_active_lift S x a ha)
        rw [hiX, hline, he] at hfix
        exact (hreadA (add_eq_left.mp hfix)).elim
    obtain ⟨y, hy⟩ := (hH iY).mp hiY
    have hiYb : mixedNormalizedActionBottom iY = b := by
      have hm := Finset.mem_image_of_mem mixedNormalizedActionBottom hiY
      change mixedNormalizedActionBottom iY ∈ B at hm
      rw [hB, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hiYne
    obtain ⟨c, hc⟩ := extension_square_norm_deviation S x y a ha
    have hh := congrArg mixedNormalizedLine hc
    change mixedNormalizedLine (S.conjAct y a) + -mixedNormalizedLine a =
      mixedNormalizedLine c + mixedNormalizedLine (S.conjAct x c) at hh
    rw [hy, hiX, hline, hline, hiYb, hiX0, mixedNormalizedRead_zero, add_zero,
      CharTwo.add_self_eq_zero] at hh
    have he : mixedNormalizedLine a + mixedNormalizedRead b a + -mixedNormalizedLine a =
        mixedNormalizedRead b a := by abel
    exact hreadA (he.symm.trans hh)

private def rankSixProjectedActionRow (j : Fin 80) (i : Fin 6) : Fin 16 :=
  if h : i.val < 5 then mixedProjectedActionRow j ⟨i.val, h⟩ else 0

private theorem rankSixProjectedActionRowRank_le (j : Fin 80) : mixedProjectedActionRowRank j ≤ 6 :=
  (mixedProjectedActionRowRank_range j).2.trans (by decide)

private theorem rankSixProjectedActionRowValue_basis (j : Fin 80)
    (hDim : mixedProjectedActionRowRank j ≤ 6) (i : Fin 6) :
    mixedProjectedActionRowValue j (Multiplicative.ofAdd
      (fun k : Fin (mixedProjectedActionRowRank j) => (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2)
        (Fin.castLE hDim k))) = rankSixProjectedActionRow j i :=
  (by decide +kernel : ∀ (r : Fin 80) (a : Fin 6),
    mixedProjectedActionRowValue r (Multiplicative.ofAdd
      (fun k : Fin (mixedProjectedActionRowRank r) => (Pi.single a (1 : ZMod 2) : Fin 6 → ZMod 2)
        (Fin.castLE (rankSixProjectedActionRowRank_le r) k))) = rankSixProjectedActionRow r a) j i

private abbrev rankSixMarkedBasis (i : Fin 6) : Q₆ :=
  Multiplicative.ofAdd (Pi.single i 1)

/-- A surjective bottom projection can be marked by one of the eighty rows.
The indexing of the six lifts agrees with the selected row. -/
private theorem exists_rank_six_mixedProjectedActionMarkedLifts {N P : Type*} [CommGroup N] [Group P]
    (S : GroupExtension N P (Multiplicative (Fin 6 → ZMod 2)))
    (A : Fin 16 → MulAut N) (hAinj : Function.Injective A) (hA0 : A 0 = 1)
    (hAxor : ∀ a b, A (a ^^^ b) = A a * A b)
    (hparam : ∀ x : P, ∃ i : Fin 16, A i = S.conjAct x)
    (X : Finset (Fin 16)) (hX : ∀ t, t ∈ X ↔ A t ∈ S.quotientActionOfCommKernel.range)
    (hproj : X.image mixedProjectedActionBottom = Finset.univ) :
    ∃ (j : Fin 80) (S' : GroupExtension N P (Multiplicative (Fin 6 → ZMod 2))) (x : Fin 6 → P),
      Function.Bijective (elementaryExtensionWord S' x) ∧
        ∀ i, S'.conjAct (x i) = A (rankSixProjectedActionRow j i) := by
  let φ := S.quotientActionOfCommKernel
  have h0 : 0 ∈ X := (hX 0).mpr (hA0.symm ▸ φ.range.one_mem)
  have hclosed (a : Fin 16) (ha : a ∈ X) (b : Fin 16) (hb : b ∈ X) : a ^^^ b ∈ X := by
    apply (hX _).mpr
    rw [hAxor]
    exact φ.range.mul_mem ((hX a).mp ha) ((hX b).mp hb)
  obtain ⟨j, hj⟩ := exists_mixedProjectedActionRow X h0 hclosed hproj
  let f : MixedProjectedActionRowDomain j →* MulAut N :=
    { toFun := fun v => A (mixedProjectedActionRowValue j v)
      map_one' := by rw [mixedProjectedActionRowValue_one, hA0]
      map_mul' := fun v w => by rw [mixedProjectedActionRowValue_mul, hAxor] }
  have hf : Function.Injective f := hAinj.comp (mixedProjectedActionRowValue_injective j)
  have heq : φ.range = f.range := by
    ext a
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨y, hy⟩ := S.rightHom_surjective q
      obtain ⟨i, hi⟩ := hparam y
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hy] at hi
      have hq : φ q ∈ φ.range := ⟨q, rfl⟩
      have hin := (hX i).mpr (hi.symm ▸ hq)
      obtain ⟨v, hv⟩ := (hj i).mp hin
      exact ⟨v, (congrArg A hv).trans hi⟩
    · rintro ⟨v, rfl⟩
      exact (hX _).mp ((hj _).mpr ⟨v, rfl⟩)
  let e := MonoidHom.ofInjective hf
  let k : φ.range ≃* MixedProjectedActionRowDomain j := (MulEquiv.subgroupCongr heq).trans e.symm
  obtain ⟨hDim, w, hw⟩ := exists_binary_action_coordinates φ k
  have hmark (i : Fin 6) : φ (w (rankSixMarkedBasis i)) = A (rankSixProjectedActionRow j i) := by
    let q := φ.rangeRestrict (w (rankSixMarkedBasis i))
    have hq : k q = Multiplicative.ofAdd
        (fun l : Fin (mixedProjectedActionRowRank j) => (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2)
          (Fin.castLE hDim l)) :=
      Multiplicative.toAdd.injective (funext (hw (Pi.single i 1)))
    have hback : f (k q) = q.val := by
      change f (e.symm (MulEquiv.subgroupCongr heq q)) = _
      exact congrArg Subtype.val (e.apply_symm_apply _)
    calc
      _ = f (k q) := hback.symm
      _ = A (rankSixProjectedActionRow j i) := by
        rw [hq]
        exact congrArg A (rankSixProjectedActionRowValue_basis j hDim i)
  choose x hx using fun i : Fin 6 => S.rightHom_surjective (w (rankSixMarkedBasis i))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 6) : T.rightHom (x i) = rankSixMarkedBasis i := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  refine ⟨j, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT, fun i => ?_⟩
  rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp,
    MonoidHom.comp_apply, hx i]
  exact hmark i

private theorem rankSixProjectedActionRowBottom (j : Fin 80) (i : Fin 6) :
    mixedProjectedActionBottom (rankSixProjectedActionRow j i) = (![1, 2, 0, 0, 0, 0] : Fin 6 → Fin 4) i :=
  (by decide +kernel : ∀ (r : Fin 80) (k : Fin 6),
    mixedProjectedActionBottom (rankSixProjectedActionRow r k) = (![1, 2, 0, 0, 0, 0] : Fin 6 → Fin 4) k) j i

private theorem rankSixMixedNormalizedRead_row (i : Fin 6) (a : N₁₆) :
    mixedNormalizedRead (![1, 2, 0, 0, 0, 0] i) a = rankSixMixedProjectedRead i a :=
  (by decide +kernel : ∀ (j : Fin 6) (z : N₁₆),
    mixedNormalizedRead (![1, 2, 0, 0, 0, 0] j) z = rankSixMixedProjectedRead j z) i a

/-- The projected branch with one prescribed marking. -/
private def RankSixFourTwoTwoProjectedChart (j : Fin 80) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N₁₆ P Q₆) (x : Fin 6 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
    ∀ i, S.conjAct (x i) = mixedNormalizedAut (rankSixProjectedActionRow j i)

/-- The canonical row places precisely the two prescribed line actions
at indices zero and one. -/
private theorem rank_six_mixed_projected_action_chart_read (j : Fin 80) (i : Fin 6) (a : N₁₆) :
    (mixedNormalizedAut (rankSixProjectedActionRow j i) a).toAdd.2 0 =
      a.toAdd.2 0 + rankSixMixedProjectedRead i a := by
  change mixedNormalizedLine (mixedNormalizedAut (rankSixProjectedActionRow j i) a) =
    mixedNormalizedLine a + rankSixMixedProjectedRead i a
  rw [mixedNormalizedAut_line, mixedNormalizedActionBottom_eq, rankSixProjectedActionRowBottom,
    rankSixMixedNormalizedRead_row]

/-- A Frattini extension with nontrivial plane action admits one of the
eighty normalized projected markings. -/
private theorem exists_rank_six_four_two_two_projected_chart_of_extension (P : FiniteGrp.{0})
    (hp : IsPGroup 2 P) (S : GroupExtension N₁₆ P Q₆) (hΦ : S.inl.range = frattini P)
    (hproj : ∃ (x : P) (d : ZMod 2) (b c : MixedSixteenPlane) (T : MixedSixteenTwoPlaneBasis), S.conjAct x = mixedSixteenFullAut d b c T ∧
      T ≠ mixedSixteenPlaneIdentity) :
    ∃ j : Fin 80, RankSixFourTwoTwoProjectedChart j P := by
  obtain ⟨U, hΦU, y, e, f, g, hy⟩ := exists_rank_six_four_two_two_shear_marking S hΦ hproj
  have hcover (x : P) : ∃ i, U.conjAct x = mixedNormalizedAut i := by
    obtain ⟨d, b, c, T, hx, hb, hc, hT⟩ := rank_six_four_two_two_actions_of_shear_marking U y e f g hy x
    obtain ⟨i, hi, _⟩ := mixedNormalizedAut_of_fullAut d b c T hb hc hT
    exact ⟨i, hx.trans hi⟩
  let H := rankSixMixedNormalizedActionSet U mixedNormalizedAut
  have hH (i : Fin 16) : i ∈ H ↔ ∃ x : P, U.conjAct x = mixedNormalizedAut i :=
    mem_rankSixMixedNormalizedActionSet U mixedNormalizedAut i
  have hnonzero : ∃ i ∈ H, mixedNormalizedActionBottom i ≠ 0 := by
    have hsq : mixedSixteenFullAut e f g mixedSixteenPlaneShear ^ 2 = 1 := by
      rw [← hy, U.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, ← map_pow,
        rankSixBinaryQuotient_square, map_one]
    obtain ⟨hf, hg⟩ := mixedSixteenFullAut_shear_involution_rows e f g hsq
    obtain ⟨i, hi, hne⟩ := mixedNormalizedAut_of_fullAut e f g mixedSixteenPlaneShear hf hg
      (Or.inr rfl)
    exact ⟨i, (hH i).mpr ⟨y, hy.trans hi⟩, hne rfl⟩
  have hbottom : H.image mixedProjectedActionBottom = Finset.univ := by
    have h := rank_six_mixed_normalized_action_bottom_surjective hp U hΦU mixedNormalizedAut
      mixedNormalizedAut_zero mixedNormalizedAut_xor hcover hnonzero
      mixedNormalizedAut_line mixedNormalizedAut_parity mixedNormalizedAut_other
    change H.image mixedNormalizedActionBottom = _ at h
    rwa [show mixedNormalizedActionBottom = mixedProjectedActionBottom from
      funext mixedNormalizedActionBottom_eq] at h
  have hrange (i : Fin 16) : i ∈ H ↔ mixedNormalizedAut i ∈ U.quotientActionOfCommKernel.range := by
    rw [hH]
    constructor
    · rintro ⟨x, hx⟩
      rw [U.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply] at hx
      exact ⟨U.rightHom x, hx⟩
    · rintro ⟨q, hq⟩
      obtain ⟨x, hx⟩ := U.rightHom_surjective q
      refine ⟨x, ?_⟩
      rw [U.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx]
      exact hq
  obtain ⟨j, V, x, hword, hact⟩ := exists_rank_six_mixedProjectedActionMarkedLifts U mixedNormalizedAut
    mixedNormalizedAut_injective mixedNormalizedAut_zero mixedNormalizedAut_xor
    (fun x => (hcover x).imp fun _ h => h.symm) H hrange hbottom
  exact ⟨j, V, x, hword, hact⟩

/-- The projected-action branch contributes eighty charts of at most forty-four bits. -/
theorem order1024_rank_six_four_two_two_projected_classes_le (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = 1024 → P E →
      ∃ S : GroupExtension N₁₆ E Q₆, S.inl.range = frattini E ∧
        ∃ (x : E) (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis),
          S.conjAct x = mixedSixteenFullAut d b c T ∧ T ≠ mixedSixteenPlaneIdentity) :
    gWith P 1024 ≤ 1407374883553280 := by
  have h := Higman.gWith_le_sum_of_order_cover RankSixFourTwoTwoProjectedChart (P := P) (n := 1024)
    (fun E hE hPE => by
      obtain ⟨S, hΦ, hproj⟩ := hP E hE hPE
      exact exists_rank_six_four_two_two_projected_chart_of_extension E
        (IsPGroup.of_card (n := 10) hE) S hΦ hproj)
  calc
    _ ≤ ∑ j : Fin 80, gWith (RankSixFourTwoTwoProjectedChart j) 1024 := h
    _ ≤ ∑ _j : Fin 80, 2 ^ 44 := sum_le_sum fun j _ =>
      gWith_rank_six_mixed_sixteen_projected_chart_le _ _
        (fun i => mixedNormalizedAut (rankSixProjectedActionRow j i))
        (rank_six_mixed_projected_action_chart_read j) (fun _ _ hj => hj)
    _ = _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_six_four_two_two_projected_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_six_four_two_two_projected_classes_le

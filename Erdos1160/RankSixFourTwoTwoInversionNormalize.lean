module

public import Erdos1160.RankFiveMixedSixteenInversionNormalize
import all Erdos1160.RankFiveMixedSixteenInversionNormalize
import Erdos1160.BinaryActionNormalize
import Erdos1160.ElementaryFrattiniSquareAction
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Transvection.Basic
import all Erdos1160.SingleActiveExtension

/-!
# Marking the inversion action on a rank-six mixed Frattini kernel

The odd square marks the first passive lift. Its parity then fixes the
cyclic parities of the other four passive lift squares.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₆" => RankSixBinaryQuotient

local instance rankSixInversionNormalizeSixteenFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance rankSixInversionNormalizeSixteenDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

private abbrev V₆ := Fin 6 → ZMod 2

private theorem rankSix_lift_square_exists {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₆) (x : P) :
    ∃ a : N₁₆, x ^ 2 = S.inl a := by
  have hm : x ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x ^ 2) = 1
    rw [map_pow, rankSixBinaryQuotient_square]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hm)
  exact ⟨a, ha.symm⟩

private theorem rankSix_exists_odd_passive_lift {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (S : GroupExtension N₁₆ P Q₆) (hΦ : S.inl.range = frattini P)
    (hact : ∀ x : P, S.conjAct x = 1 ∨ S.conjAct x = MulEquiv.inv N₁₆) :
    ∃ (x : P) (a : N₁₆), x ^ 2 = S.inl a ∧ inversionSixteenParity a = 1 ∧
      S.conjAct x = 1 ∧ S.rightHom x ≠ 1 := by
  have hex : ∃ (x : P) (a : N₁₆), x ^ 2 = S.inl a ∧ inversionSixteenParity a ≠ 0 := by
    by_contra! h
    let K := oddParityHom.ker.map S.inl
    let : K.Normal := ⟨fun _ hb y => by
      obtain ⟨b, hb, rfl⟩ := hb
      rw [← S.inl_conjAct_comm]
      apply Subgroup.mem_map_of_mem
      change oddParityHom b = 1 at hb
      change oddParityHom (S.conjAct y b) = 1
      rcases hact y with hy | hy
      · simpa only [hy, MulAut.one_apply] using hb
      · rw [hy]
        exact (parity_inverse b).trans hb⟩
    have hs (y : P) : y ^ 2 ∈ K := by
      obtain ⟨a, ha⟩ := rankSix_lift_square_exists S y
      rw [ha]
      apply Subgroup.mem_map_of_mem
      exact MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd (h y a ha))
    have hincl := frattini_le_normal_of_squares_mem hP K hs
    rw [← hΦ] at hincl
    let a : N₁₆ := Multiplicative.ofAdd (1, 0)
    obtain ⟨b, hb, hba⟩ := hincl (show S.inl a ∈ S.inl.range from ⟨a, rfl⟩)
    exact (by decide +kernel : oddParityHom a ≠ 1)
      (S.inl_injective hba ▸ MonoidHom.mem_ker.mp hb)
  obtain ⟨x, a, ha, hp⟩ := hex
  have hp' := (by decide +kernel : ∀ p : ZMod 2, p ≠ 0 → p = 1) _ hp
  have hpass : S.conjAct x = 1 := (hact x).resolve_right fun hx => by
    have hfix := fixed_square_of_active_lift S x a ha
    rw [hx] at hfix
    exact hp (fixed_even a hfix)
  refine ⟨x, a, ha, hp', hpass, fun hc => ?_⟩
  have hmem : x ∈ S.inl.range := S.range_inl_eq_ker_rightHom ▸ MonoidHom.mem_ker.mpr hc
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp hmem
  have hab := S.inl_injective (ha.symm.trans (by rw [← hb, map_pow]))
  exact hp (hab.symm ▸ even_square b)

private theorem rankSix_coordinate_basis_with_prescribed_passive (f : V₆ →ₗ[ZMod 2] ZMod 2)
    (hf : Function.Surjective f) (v : V₆) (hv : f v = 0) (hvne : v ≠ 0) :
    ∃ e : V₆ ≃ₗ[ZMod 2] V₆, (∀ z, f (e z) = z 0) ∧ e (Pi.single 1 1) = v := by
  classical
  obtain ⟨L, hL⟩ := exists_binary_linear_first_coordinate 5 f hf
  let w := L.symm v
  have hw₀ : w 0 = 0 := by
    change (L.symm v) 0 = 0
    rw [← hL (L.symm v), L.apply_symm_apply, hv]
  have hw_ne : w ≠ 0 := by
    intro h
    apply hvne
    rw [← L.apply_symm_apply v]
    change L w = 0
    rw [h, map_zero]
  have he : ∃ j : Fin 6, w j ≠ 0 := by
    by_contra! h
    exact hw_ne (funext h)
  obtain ⟨j, hj⟩ := he
  have hj₀ : j ≠ 0 := fun h => hj (h.symm ▸ hw₀)
  have hj₁ := (by decide +kernel : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hj
  let σ := Equiv.swap (1 : Fin 6) j
  let M := LinearEquiv.piCongrLeft' (ZMod 2) (fun _ : Fin 6 => ZMod 2) σ.symm
  have hσ₀ : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj₀.symm
  have hσ₁ : σ 1 = j := Equiv.swap_apply_left _ _
  have hM (z : V₆) (i : Fin 6) : M z i = z (σ i) := rfl
  have hM₁ : M (Pi.single 1 1) = Pi.single j 1 := by
    funext i
    rw [hM]
    by_cases hi : i = j
    · subst i
      have hσj : σ j = 1 := Equiv.swap_apply_right _ _
      rw [hσj, Pi.single_eq_same, Pi.single_eq_same]
    · have hσi : σ i ≠ 1 := by
        intro h
        exact hi (σ.injective (h.trans (Equiv.swap_apply_right _ _).symm))
      rw [Pi.single_eq_of_ne hσi, Pi.single_eq_of_ne hi]
  let u : V₆ := w + Pi.single j 1
  have huj : (LinearMap.proj j : V₆ →ₗ[ZMod 2] ZMod 2) u = 0 := by
    change w j + (Pi.single j (1 : ZMod 2) : V₆) j = 0
    rw [hj₁, Pi.single_eq_same]
    decide +kernel
  have hu₀ : u 0 = 0 := by
    change w 0 + (Pi.single j (1 : ZMod 2) : V₆) 0 = 0
    rw [hw₀, Pi.single_eq_of_ne hj₀.symm, add_zero]
  let R := LinearEquiv.transvection huj
  refine ⟨(M.trans R).trans L, ?_, ?_⟩
  · intro z
    change f (L (R (M z))) = z 0
    rw [hL, LinearEquiv.transvection.apply]
    change M z 0 + M z j * u 0 = z 0
    rw [hM, hσ₀, hu₀, mul_zero, add_zero]
  · change L (R (M (Pi.single 1 1))) = v
    rw [hM₁, LinearEquiv.transvection.apply]
    change L (Pi.single j 1 + (Pi.single j (1 : ZMod 2) : V₆) j • u) = v
    rw [Pi.single_eq_same, one_smul]
    have hu : Pi.single j 1 + u = w := by
      funext i
      change (Pi.single j (1 : ZMod 2) : V₆) i +
        (w i + (Pi.single j (1 : ZMod 2) : V₆) i) = w i
      rw [add_comm (w i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [hu, L.apply_symm_apply]

private theorem rankSix_exists_standard_chart_with_odd_pivot {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (S : GroupExtension N₁₆ P Q₆) (hΦ : S.inl.range = frattini P)
    (hact : ∀ x : P, S.conjAct x = 1 ∨ S.conjAct x = MulEquiv.inv N₁₆)
    (hne : ∃ x : P, S.conjAct x = MulEquiv.inv N₁₆) :
    ∃ (T : GroupExtension N₁₆ P Q₆) (x : Fin 6 → P),
      (∀ i, T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
      T.conjAct (x 0) = MulEquiv.inv N₁₆ ∧ (∀ i ≠ 0, T.conjAct (x i) = 1) ∧
      ∃ a : N₁₆, x 1 ^ 2 = T.inl a ∧ inversionSixteenParity a = 1 := by
  classical
  let φ := S.quotientActionOfCommKernel
  have hmem (q : Q₆) : φ q = 1 ∨ φ q = MulEquiv.inv N₁₆ := by
    obtain ⟨x, hx⟩ := S.rightHom_surjective q
    have h := hact x
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx] at h
    exact h
  have hcard : Nat.card φ.range = 2 := by
    let U : Set (MulAut N₁₆) := {1, MulEquiv.inv N₁₆}
    have he : (φ.range : Set (MulAut N₁₆)) = U := by
      ext a
      constructor
      · rintro ⟨q, rfl⟩
        have hh := hmem q
        change φ q ∈ ({1, MulEquiv.inv N₁₆} : Set (MulAut N₁₆))
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hh
      · intro h
        change a ∈ ({1, MulEquiv.inv N₁₆} : Set (MulAut N₁₆)) at h
        rcases (show a = 1 ∨ a = MulEquiv.inv N₁₆ by simpa only
          [Set.mem_insert_iff, Set.mem_singleton_iff] using h) with rfl | rfl
        · exact ⟨1, map_one _⟩
        · obtain ⟨x, hx⟩ := hne
          refine ⟨S.rightHom x, ?_⟩
          rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply] at hx
          exact hx
    change Nat.card (φ.range : Set (MulAut N₁₆)) = 2
    rw [Nat.card_coe_set_eq, he]
    exact Set.ncard_pair inversion_nonidentity.symm
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B := Multiplicative (ZMod 2)
  have hB : Nat.card B = 2 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let k : φ.range ≃* B := mulEquivOfPrimeCardEq hcard hB
  let ψ := k.toMonoidHom.comp φ.rangeRestrict
  let f : V₆ →ₗ[ZMod 2] ZMod 2 := (AddMonoidHom.toMultiplicative.symm ψ).toZModLinearMap 2
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨x, hx⟩ := k.surjective.comp φ.rangeRestrict_surjective (Multiplicative.ofAdd b)
    exact ⟨Multiplicative.toAdd x, congrArg Multiplicative.toAdd hx⟩
  obtain ⟨y, a, ha, hp, hya, hyn⟩ := rankSix_exists_odd_passive_lift hP S hΦ hact
  let v : V₆ := (S.rightHom y).toAdd
  have hvne : v ≠ 0 := fun h => hyn (Multiplicative.toAdd.injective h)
  have hv : f v = 0 := by
    change (k (φ.rangeRestrict (S.rightHom y))).toAdd = 0
    have hy : φ.rangeRestrict (S.rightHom y) = 1 := by
      apply Subtype.ext
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply] at hya
      exact hya
    rw [hy, map_one]
    rfl
  obtain ⟨L, hL, hLv⟩ := rankSix_coordinate_basis_with_prescribed_passive f hf v hv hvne
  let e : Q₆ ≃* Q₆ := L.toAddEquiv.toMultiplicative
  let T := remarkExtensionQuotient S e.symm
  choose z hz using fun i : Fin 6 => S.rightHom_surjective (e (Multiplicative.ofAdd (Pi.single i 1)))
  let x (i : Fin 6) := if i = 1 then y else z i
  have hx (i : Fin 6) : S.rightHom (x i) = e (Multiplicative.ofAdd (Pi.single i 1)) := by
    by_cases hi : i = 1
    · subst i
      rw [show x 1 = y by simp [x]]
      exact (congrArg Multiplicative.ofAdd hLv).symm
    · simpa [x, hi] using hz i
  have hcalc (i : Fin 6) : k (φ.rangeRestrict (S.rightHom (x i))) =
      Multiplicative.ofAdd ((Pi.single i (1 : ZMod 2) : V₆) 0) := by
    rw [hx]
    exact congrArg Multiplicative.ofAdd (hL (Pi.single i 1))
  refine ⟨T, x, fun i => ?_, ?_, fun i hi => ?_, ⟨a, ?_, hp⟩⟩
  · change e.symm (S.rightHom (x i)) = _
    rw [hx, e.symm_apply_apply]
  · have h := hcalc 0
    rw [Pi.single_eq_same] at h
    rw [remarkExtensionQuotient_conjAct]
    apply (hact (x 0)).resolve_left
    intro he
    have he' : φ.rangeRestrict (S.rightHom (x 0)) = 1 := by
      apply Subtype.ext
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply] at he
      exact he
    rw [he', map_one] at h
    exact (by decide +kernel : (1 : B) ≠ Multiplicative.ofAdd (1 : ZMod 2)) h
  · have h := hcalc i
    rw [Pi.single_eq_of_ne hi.symm] at h
    have he' : φ.rangeRestrict (S.rightHom (x i)) = 1 := k.injective (h.trans (map_one k).symm)
    rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
    exact congrArg Subtype.val he'
  · change x 1 ^ 2 = S.inl a
    simpa [x] using ha

private theorem rankSix_passive_product_square_parity {E : Type*} [Group E]
    (S : GroupExtension N₁₆ E Q₆) (x u v : E)
    (hx : S.conjAct x = MulEquiv.inv N₁₆) (hu : S.conjAct u = 1) (hv : S.conjAct v = 1)
    (a c : N₁₆) (ha : u ^ 2 = S.inl a) (hc : v ^ 2 = S.inl c) :
    ∃ d : N₁₆, (u * v) ^ 2 = S.inl d ∧
      inversionSixteenParity d = inversionSixteenParity a + inversionSixteenParity c := by
  have hk : v * u * (u * v)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (v * u * (u * v)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom v) (S.rightHom u), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  have hb' : v * u = S.inl b * (u * v) := by rw [hb, inv_mul_cancel_right]
  have hfix := fixed_swap_of_passive_lifts S x u v hu hv b hb'
  rw [hx] at hfix
  change b⁻¹ = b at hfix
  refine ⟨b * (a * c), ?_, inversion_parity_of_fixed_mul b a c hfix⟩
  calc
    (u * v) ^ 2 = u * (v * u) * v := by simp only [pow_two, mul_assoc]
    _ = u * (S.inl b * (u * v)) * v := by rw [hb']
    _ = (u * S.inl b) * (u * v) * v := by simp only [mul_assoc]
    _ = (S.inl b * u) * (u * v) * v := by rw [(commute_inl_of_trivial_lift S u hu b).eq]
    _ = S.inl b * (u ^ 2 * v ^ 2) := by simp only [pow_two, mul_assoc]
    _ = S.inl (b * (a * c)) := by rw [ha, hc, map_mul, map_mul]

private theorem rankSix_marked_passive_parities {P : Type} [Group P]
    (S : GroupExtension N₁₆ P Q₆) (x : Fin 6 → P)
    (hx : ∀ i, S.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1))
    (hactive : S.conjAct (x 0) = MulEquiv.inv N₁₆)
    (hpassive : ∀ i ≠ 0, S.conjAct (x i) = 1)
    (hodd : ∃ a : N₁₆, x 1 ^ 2 = S.inl a ∧ inversionSixteenParity a = 1) :
    ∃ (T : GroupExtension N₁₆ P Q₆) (y : Fin 6 → P),
      (∀ i, T.rightHom (y i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
      T.conjAct (y 0) = MulEquiv.inv N₁₆ ∧ (∀ i ≠ 0, T.conjAct (y i) = 1) ∧
      ∀ i ≠ 0, ∃ a : N₁₆, y i ^ 2 = T.inl a ∧
        inversionSixteenParity a = (Pi.single 1 (1 : ZMod 2) : V₆) i := by
  classical
  choose a ha using fun i => rankSix_lift_square_exists S (x i)
  obtain ⟨z, hz, hpz⟩ := hodd
  have ha₁ : inversionSixteenParity (a 1) = 1 :=
    (S.inl_injective (hz.symm.trans (ha 1))) ▸ hpz
  let coeff (i : Fin 6) : ZMod 2 := if i = 0 ∨ i = 1 then 0 else inversionSixteenParity (a i)
  have hc₀ : coeff 0 = 0 := ite_eq_left (Or.inl rfl)
  have hc₁ : coeff 1 = 0 := ite_eq_left (Or.inr rfl)
  let basis := Pi.basisFun (ZMod 2) (Fin 6)
  let f : V₆ →ₗ[ZMod 2] ZMod 2 := basis.constr (ZMod 2) coeff
  have hf (i : Fin 6) : f (Pi.single i 1) = coeff i := by
    simpa only [basis, Pi.basisFun_apply] using basis.constr_basis (ZMod 2) coeff i
  let w := LinearEquiv.transvection ((hf 1).trans hc₁)
  let T := remarkExtensionQuotient S w.toAddEquiv.toMultiplicative.symm
  let y (i : Fin 6) := if coeff i = 0 then x i else x i * x 1
  have hy (i : Fin 6) :
      S.rightHom (y i) = w.toAddEquiv.toMultiplicative (Multiplicative.ofAdd (Pi.single i 1)) := by
    change S.rightHom (y i) = Multiplicative.ofAdd (w (Pi.single i 1))
    rw [LinearEquiv.transvection.apply, hf]
    by_cases hi : coeff i = 0
    · simpa [y, hi] using hx i
    · simp only [y, ite_eq_right hi, zmod_two_eq_one_of_ne_zero _ hi, one_smul, map_mul, hx i, hx 1]
      rfl
  have h₁ : (1 : Fin 6) ≠ 0 := by decide
  refine ⟨T, y, ?_, ?_, ?_, ?_⟩
  · intro i
    change w.toAddEquiv.toMultiplicative.symm (S.rightHom (y i)) = _
    rw [hy, MulEquiv.symm_apply_apply]
  · rw [remarkExtensionQuotient_conjAct]
    simpa [y, hc₀] using hactive
  · intro i hi
    rw [remarkExtensionQuotient_conjAct]
    by_cases hc : coeff i = 0
    · simpa [y, hc] using hpassive i hi
    · simp [y, hc, hpassive i hi, hpassive 1 h₁]
  · intro i hi
    change ∃ d : N₁₆, y i ^ 2 = S.inl d ∧ inversionSixteenParity d =
      (Pi.single 1 (1 : ZMod 2) : V₆) i
    by_cases hij : i = 1
    · subst i
      exact ⟨a 1, by simpa [y, hc₁] using ha 1, by simpa using ha₁⟩
    · have hc : coeff i = inversionSixteenParity (a i) := by simp [coeff, hi, hij]
      rw [Pi.single_eq_of_ne hij]
      by_cases hzero : coeff i = 0
      · exact ⟨a i, by simpa [y, hzero] using ha i, hc.symm.trans hzero⟩
      · obtain ⟨d, hd, hdp⟩ := rankSix_passive_product_square_parity S (x 0) (x i) (x 1)
          hactive (hpassive i hi) (hpassive 1 h₁) (a i) (a 1) (ha i) (ha 1)
        exact ⟨d, by simpa [y, hzero] using hd, by
          rw [hdp, ← hc, zmod_two_eq_one_of_ne_zero _ hzero, ha₁]
          decide +kernel⟩

private theorem rankSix_changeKernel_inversion_action {P : Type} [Group P]
    (S : GroupExtension N₁₆ P Q₆) (u : MulAut N₁₆) (x : P)
    (hx : S.conjAct x = 1 ∨ S.conjAct x = MulEquiv.inv N₁₆) :
    (changeKernel u.symm S).conjAct x = S.conjAct x := by
  let T := changeKernel u.symm S
  apply MulEquiv.ext
  intro a
  apply T.inl_injective
  rw [T.inl_conjAct_comm]
  change x * S.inl (u.symm a) * x⁻¹ = S.inl (u.symm (S.conjAct x a))
  rw [← S.inl_conjAct_comm]
  apply congrArg S.inl
  rcases hx with h | h
  · simp only [h, MulAut.one_apply]
  · rw [h]
    exact (map_inv u.symm a).symm

/-- The mixed rank-six Frattini family whose conjugation image is generated by inversion. -/
def RankSixMixedSixteenInvertingFrattini (P : FiniteGrp.{0}) : Prop :=
  ∃ S : GroupExtension N₁₆ P Q₆, S.inl.range = frattini P ∧
    (∀ x : P, S.conjAct x = 1 ∨ S.conjAct x = MulEquiv.inv N₁₆) ∧
    ∃ x : P, S.conjAct x = MulEquiv.inv N₁₆

/-- The normalized mark uses the odd cyclic square at the first passive position. -/
theorem rankSix_invertingFrattini_marked_lifts (P : FiniteGrp.{0}) (hP : Nat.card P = 1024)
    (h : RankSixMixedSixteenInvertingFrattini P) :
    ∃ (S : GroupExtension N₁₆ P Q₆) (x : Fin 6 → P),
      (∀ i, S.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
      S.conjAct (x 0) = MulEquiv.inv N₁₆ ∧
      (∀ i ≠ 0, S.conjAct (x i) = 1) ∧
      (∃ a : N₁₆, x 1 ^ 2 = S.inl a ∧ inversionSixteenParity a = 1 ∧ a.toAdd.2 = 0) ∧
      ∀ i ≠ 0, ∃ a : N₁₆, x i ^ 2 = S.inl a ∧
        inversionSixteenParity a = (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) i := by
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨S, hΦ, hact, hne⟩ := h
  obtain ⟨T, x, hx, ha, hp', hodd⟩ := rankSix_exists_standard_chart_with_odd_pivot hp S hΦ hact hne
  obtain ⟨U, y, hy, hya, hyp, hys⟩ := rankSix_marked_passive_parities T x hx ha hp' hodd
  obtain ⟨a, ha⟩ := rankSix_lift_square_exists U (y 0)
  obtain ⟨b, hb, hbp⟩ := hys 1 (by decide)
  rw [Pi.single_eq_same] at hbp
  have hfix := fixed_square_of_active_lift U (y 0) a ha
  rw [hya] at hfix
  obtain ⟨u, hu, _, hub⟩ := normalized_kernel_coordinates a b hfix hbp
  let S' := changeKernel u.symm U
  have hS (d : N₁₆) : S'.inl (u d) = U.inl d := by
    change U.inl (u.symm (u d)) = U.inl d
    rw [u.symm_apply_apply]
  refine ⟨S', y, hy, ?_,
    fun i hi => ?_, ⟨u b, hb.trans (hS b).symm, (hu b).trans hbp, hub⟩, fun i hi => ?_⟩
  · exact (rankSix_changeKernel_inversion_action U u (y 0) (Or.inr hya)).trans hya
  · exact (rankSix_changeKernel_inversion_action U u (y i) (Or.inl (hyp i hi))).trans (hyp i hi)
  · obtain ⟨d, hd, hp⟩ := hys i hi
    exact ⟨u d, hd.trans (hS d).symm, (hu d).trans hp⟩

end Erdos1160

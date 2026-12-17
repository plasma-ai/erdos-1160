module

public import Erdos1160.OrderSevenHundredFiftySixSimpleCore
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Shared subgroups in the simple order-756 case

An order-three subgroup contained in two Sylow three subgroups has a
centralizer of order thirty-six. Its four Sylow three subgroups correspond
to the four Sylow three subgroups of the ambient group that contain the
given subgroup.
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] [Fact (Nat.Prime 3)]

omit [IsSimpleGroup G] in
private theorem order756_card_normalizer_inside_sylow_three
    (hG : Nat.card G = 756) (R : Subgroup G) (hR : Nat.card R = 3)
    (P : Sylow 3 G) (hRP : R ≤ P) :
    9 ∣ Nat.card ((Subgroup.normalizer (R : Set G)).subgroupOf (P : Subgroup G)) := by
  let U := R.subgroupOf (P : Subgroup G)
  have hU : Nat.card U = 3 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRP).toEquiv).trans hR
  have hUtop : U < ⊤ := lt_top_iff_ne_top.mpr (fun h => by
    rw [h, Subgroup.card_top, order756_sylow_three_card hG P] at hU
    omega)
  let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  have hN := Group.normalizerCondition_of_isNilpotent U hUtop
  have hcard_lt : Nat.card U < Nat.card (Subgroup.normalizer (U : Set P)) :=
    Nat.lt_of_not_ge fun h => hN.ne (Subgroup.eq_of_le_of_card_ge hN.le h)
  have hd : Nat.card (Subgroup.normalizer (U : Set P)) ∣ 27 :=
    order756_sylow_three_card hG P ▸ Subgroup.card_subgroup_dvd_card _
  have htest : ∀ d : Fin 28, 3 < (d : ℕ) → (d : ℕ) ∣ 27 → 9 ∣ (d : ℕ) := by
    decide +kernel
  rw [Subgroup.subgroupOf_normalizer_eq hRP]
  exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ (hU ▸ hcard_lt) hd

private theorem order756_sylow_three_eq_of_common_order_nine
    (hG : Nat.card G = 756) {P Q : Sylow 3 G}
    (K : Subgroup G) (hK : 9 ∣ Nat.card K) (hKP : K ≤ P) (hKQ : K ≤ Q) :
    P = Q := by
  by_contra hn
  rcases order756_sylow_three_inf_card hG P Q hn with h | h
  · exact (by decide : ¬ 9 ∣ 1) (h ▸ hK.trans (Subgroup.card_dvd_of_le (le_inf hKP hKQ)))
  · exact (by decide : ¬ 9 ∣ 3) (h ▸ hK.trans (Subgroup.card_dvd_of_le (le_inf hKP hKQ)))

/-- An order-three subgroup shared by distinct Sylow three subgroups has
centralizer of order thirty-six, with four Sylow three subgroups. Exactly
four Sylow three subgroups of the ambient group contain it. -/
theorem order756_shared_line_data (hG : Nat.card G = 756) (R : Subgroup G) (hR : Nat.card R = 3)
    (hshared : ∃ P Q : Sylow 3 G, P ≠ Q ∧ R ≤ (P : Subgroup G) ∧ R ≤ (Q : Subgroup G)) :
    Nat.card (Subgroup.centralizer (R : Set G)) = 36 ∧
      Nat.card (Sylow 3 (Subgroup.centralizer (R : Set G))) = 4 ∧
      Nat.card {P : Sylow 3 G // R ≤ (P : Subgroup G)} = 4 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let M := Subgroup.normalizer (R : Set G)
  let T (P : Sylow 3 G) := ((P : Subgroup G) ⊓ M).subgroupOf M
  have hT (P : Sylow 3 G) (hRP : R ≤ P) : 9 ∣ Nat.card (T P) := by
    have h := order756_card_normalizer_inside_sylow_three hG R hR P hRP
    let K := (P : Subgroup G) ⊓ M
    have hM := Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show K ≤ M from inf_le_right)).toEquiv
    have hP := Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show K ≤ P from inf_le_left)).toEquiv
    change 9 ∣ Nat.card (M.subgroupOf (P : Subgroup G)) at h
    have he : M.subgroupOf (P : Subgroup G) = K.subgroupOf (P : Subgroup G) := by
      change M.subgroupOf (P : Subgroup G) = ((P : Subgroup G) ⊓ M).subgroupOf (P : Subgroup G)
      rw [inf_comm, Subgroup.inf_subgroupOf_right]
    rw [he, hP] at h
    rw [show T P = K.subgroupOf M from rfl, hM]
    exact h
  have hTp (P : Sylow 3 G) : IsPGroup 3 (T P) := by
    let K := (P : Subgroup G) ⊓ M
    have hK : IsPGroup 3 K := P.isPGroup'.of_injective
      (Subgroup.inclusion (show K ≤ P from inf_le_left)) (Subgroup.inclusion_injective inf_le_left)
    exact hK.of_equiv (Subgroup.subgroupOfEquivOfLe (show K ≤ M from inf_le_right)).symm
  obtain ⟨P, Q, hpq, hRP, hRQ⟩ := hshared
  obtain ⟨V, hTV⟩ := (hTp P).exists_le_sylow
  have hV9 : 9 ∣ Nat.card V := (hT P hRP).trans (Subgroup.card_dvd_of_le hTV)
  have hM3 : 1 < Nat.card (Sylow 3 M) := by
    by_contra! h
    let : Subsingleton (Sylow 3 M) := Finite.card_le_one_iff_subsingleton.mp h
    obtain ⟨W, hTW⟩ := (hTp Q).exists_le_sylow
    have hTW' : T Q ≤ V := (Subsingleton.elim W V) ▸ hTW
    obtain ⟨U, hU⟩ := (V.isPGroup'.map M.subtype).exists_le_sylow
    have hEq (X : Sylow 3 G) (hRX : R ≤ X) (hVX : T X ≤ V) : X = U := by
      let K := (X : Subgroup G) ⊓ M
      have hKM : K ≤ M := inf_le_right
      have hcard := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKM).toEquiv
      have hK9 : 9 ∣ Nat.card K := hcard ▸ hT X hRX
      have hKU : K ≤ U := by
        have h := (Subgroup.map_mono hVX).trans hU
        change ((K.subgroupOf M).map M.subtype) ≤ (U : Subgroup G) at h
        rwa [Subgroup.map_subgroupOf_eq_of_le hKM] at h
      exact order756_sylow_three_eq_of_common_order_nine hG K hK9 inf_le_left hKU
    exact hpq ((hEq P hRP hTV).trans (hEq Q hRQ hTW').symm)
  have hM7 := order756_not_dvd_card_normalizer_order_three hG R hR
  have hMle : Nat.card M ≤ 84 := by
    have hidx := order756_simple_index_ge_nine hG M (by
      intro h
      let : R.Normal := Subgroup.normalizer_eq_top_iff.mp h
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with h | h
      · rw [h, Subgroup.card_bot] at hR
        omega
      · rw [h, Subgroup.card_top, hG] at hR
        omega)
    have h := Nat.mul_le_mul_left (Nat.card M) hidx
    rw [M.card_mul_index, hG] at h
    omega
  have hVlo : 9 ≤ Nat.card V := Nat.le_of_dvd Nat.card_pos hV9
  have hVprod := V.card_mul_index
  have hVidx : V.index ≤ 9 := by
    have h := Nat.mul_le_mul_right V.index hVlo
    rw [hVprod] at h
    omega
  have hn3div := V.card_dvd_index
  have hn3b := (Nat.le_of_dvd (Nat.pos_of_ne_zero V.index_ne_zero_of_finite) hn3div).trans hVidx
  have hn3mod := card_sylow_modEq_one 3 M
  change Nat.card (Sylow 3 M) % 3 = 1 at hn3mod
  have hn3 : Nat.card (Sylow 3 M) = 4 := by
    rcases (show Nat.card (Sylow 3 M) = 4 ∨ Nat.card (Sylow 3 M) = 7 by omega) with h | h
    · exact h
    · exact (hM7 ((h ▸ hn3div).trans V.index_dvd_card)).elim
  have hM36d : 36 ∣ Nat.card M := hVprod ▸ Nat.mul_dvd_mul hV9 (hn3 ▸ hn3div)
  have hM36 : Nat.card M = 36 := by
    have hcard : Nat.card M ∣ 756 := hG ▸ M.card_subgroup_dvd_card
    have htest : ∀ d : Fin 85, 36 ∣ (d : ℕ) → (d : ℕ) ∣ 756 → (d : ℕ) = 36 := by
      decide +kernel
    exact htest ⟨_, Nat.lt_succ_of_le hMle⟩ hM36d hcard
  let C := Subgroup.centralizer (R : Set G)
  have hCM : C ≤ M := Subgroup.centralizer_le_normalizer _
  have hCeq : C = M := by
    let f := R.normalizerMonoidHom
    let : IsCyclic R := isCyclic_of_prime_card hR
    have hAut : Nat.card (MulAut R) = 2 := by rw [IsCyclic.card_mulAut, hR]; decide
    have hR2 : Nat.card f.range ∣ 2 := hAut ▸ f.range.card_subgroup_dvd_card
    have hker : Nat.card f.ker = Nat.card C := by
      rw [Subgroup.normalizerMonoidHom_ker]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCM).toEquiv
    have hprod := Subgroup.card_ker_mul_card_range f
    change Nat.card f.ker * Nat.card f.range = Nat.card M at hprod
    rw [hker, hM36] at hprod
    rcases (Nat.dvd_prime Nat.prime_two).mp hR2 with hr | hr
    · exact Subgroup.eq_of_le_of_card_ge hCM (by rw [hr, mul_one] at hprod; rw [hM36, hprod])
    · have hk : Nat.card f.ker = 18 := by rw [hr] at hprod; omega
      let Z : Sylow 3 f.ker := default
      have hZ : Nat.card Z = 9 ∧ Z.index = 2 :=
        sylow_card_index_of_card_eq_prime_pow_mul Z (a := 2) (k := 2) hk (by decide)
      have hd : Nat.card (Sylow 3 f.ker) ∣ 2 := hZ.2 ▸ Z.card_dvd_index
      have h1 : Nat.card (Sylow 3 f.ker) = 1 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
        · exact h
        · have hm := card_sylow_modEq_one 3 f.ker
          rw [h] at hm
          exact ((by decide : ¬ (2 : ℕ) ≡ 1 [MOD 3]) hm).elim
      let : Subsingleton (Sylow 3 f.ker) := Finite.card_le_one_iff_subsingleton.mp h1.le
      let : (Z : Subgroup f.ker).Characteristic := Z.characteristic_of_subsingleton
      let K := (Z : Subgroup f.ker).map f.ker.subtype
      have hK : Nat.card K = 9 := (Subgroup.card_map_of_injective f.ker.subtype_injective).trans hZ.1
      let U : Sylow 3 M := Sylow.ofCard K (by rw [hK, hM36]; decide +kernel)
      have hUn : (U : Subgroup M).Normal := inferInstanceAs K.Normal
      let : Unique (Sylow 3 M) := U.unique_of_normal hUn
      have h : Nat.card (Sylow 3 M) = 1 := Nat.card_unique
      omega
  have hV (V : Sylow 3 M) : Nat.card V = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul V (a := 2) (k := 4) hM36 (by decide)).1
  have hcardT (P : Sylow 3 G) (hRP : R ≤ P) : Nat.card (T P) = 9 := by
    obtain ⟨V, hTV⟩ := (hTp P).exists_le_sylow
    exact Nat.dvd_antisymm (hV V ▸ Subgroup.card_dvd_of_le hTV) (hT P hRP)
  let encode (P : {P : Sylow 3 G // R ≤ (P : Subgroup G)}) : Sylow 3 M :=
    Sylow.ofCard (T P.val) (by rw [hcardT P.val P.property, hM36]; decide +kernel)
  have henc : Function.Injective encode := by
    intro P Q h
    apply Subtype.ext
    let K := (P.val : Subgroup G) ⊓ M
    have hK9 : 9 ∣ Nat.card K :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show K ≤ M from inf_le_right)).toEquiv) ▸
        hT P.val P.property
    have hT' : T P.val = T Q.val := congrArg Sylow.toSubgroup h
    have heq : K = (Q.val : Subgroup G) ⊓ M := by
      have h := congrArg (Subgroup.map M.subtype) hT'
      change (K.subgroupOf M).map M.subtype = (((Q.val : Subgroup G) ⊓ M).subgroupOf M).map M.subtype at h
      rwa [Subgroup.map_subgroupOf_eq_of_le inf_le_right,
        Subgroup.map_subgroupOf_eq_of_le inf_le_right] at h
    exact order756_sylow_three_eq_of_common_order_nine hG K hK9 inf_le_left (heq ▸ inf_le_left)
  have hsurj : Function.Surjective encode := by
    intro V
    let K := (V : Subgroup M).map M.subtype
    obtain ⟨P, hKP⟩ := (V.isPGroup'.map M.subtype).exists_le_sylow
    let U := R.subgroupOf M
    have hRM : R ≤ M := Subgroup.le_normalizer
    have hU : Nat.card U = 3 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRM).toEquiv).trans hR
    let : U.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hRM).mpr le_rfl
    have hUV : U ≤ V := (IsPGroup.of_card (n := 1) (show Nat.card U = 3 ^ 1 from hU)).le_sylow_of_normal V
    have hRK : R ≤ K := by
      have h := Subgroup.map_mono (f := M.subtype) hUV
      rwa [Subgroup.map_subgroupOf_eq_of_le hRM] at h
    have hRP := hRK.trans hKP
    refine ⟨⟨P, hRP⟩, Sylow.ext ?_⟩
    change T P = (V : Subgroup M)
    symm
    apply Subgroup.eq_of_le_of_card_ge ?_ ((hcardT P hRP).trans (hV V).symm).le
    intro x hx
    exact ⟨hKP (Subgroup.mem_map_of_mem M.subtype hx), x.property⟩
  have hcount := Nat.card_congr (Equiv.ofBijective encode ⟨henc, hsurj⟩)
  change Nat.card C = 36 ∧ Nat.card (Sylow 3 C) = 4 ∧ _
  rw [hCeq]
  exact ⟨hM36, hn3, hcount.trans hn3⟩

end Erdos1160

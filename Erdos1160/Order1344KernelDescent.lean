module

public import Erdos1160.Order1344KernelsTwoFour
public import Erdos1160.OrderTwelveCharacteristic
import Erdos1160.NormalPrime
import Erdos1160.OrderTwentyFourSylow
import Erdos1160.SymmetricFourKleinComplement

/-!
# Passing to characteristic subgroups of small kernels

Characteristic subgroups of the kernel remain normal in the total group.
This reduces the larger Sylow-action kernels to order three, four, or eight.
-/

@[expose] public section

open CategoryTheory Equiv Subgroup

namespace Erdos1160

private theorem exists_characteristic_of_card_twenty_four {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 24) :
    ∃ L : Subgroup K, L.Characteristic ∧
      (Nat.card L = 3 ∨ Nat.card L = 4 ∨ Nat.card L = 8) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 3 K := default
  by_cases hP : (P : Subgroup K).Normal
  · let : (P : Subgroup K).Normal := hP
    have uniq (R : Sylow 3 K) : R = P := by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq K P R
      exact Sylow.smul_eq_of_normal
    let : Subsingleton (Sylow 3 K) := ⟨fun R S => (uniq R).trans (uniq S).symm⟩
    have hPc := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 8)
      hK (by decide)).1
    exact ⟨P, P.characteristic_of_subsingleton, Or.inl (by simpa only [pow_one] using hPc)⟩
  rcases order_twenty_four_of_nonnormal_three hK P hP with ⟨H, hH, hHc⟩ | hs
  · let : H.Normal := hH
    let S : Sylow 2 K := Sylow.ofCard H (by rw [hK, hHc]; decide +kernel)
    let : (S : Subgroup K).Normal := hH
    have uniq (R : Sylow 2 K) : R = S := by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq K S R
      exact Sylow.smul_eq_of_normal
    let : Subsingleton (Sylow 2 K) := ⟨fun R T => (uniq R).trans (uniq T).symm⟩
    exact ⟨S, S.characteristic_of_subsingleton, Or.inr (Or.inr hHc)⟩
  · obtain ⟨e⟩ := hs
    let A := alternatingGroup (Fin 4)
    have hAindex : A.index = 2 := alternatingGroup.index_eq_two
    let : A.Characteristic := characteristic_iff_map_eq.mpr (fun f =>
      Equiv.Perm.eq_alternatingGroup_of_index_eq_two
        ((A.index_map_equiv f).trans hAindex))
    let VA := alternatingGroup.kleinFour (Fin 4)
    let : VA.Characteristic := alternatingGroup.characteristic_kleinFour (by simp)
    let V := VA.map A.subtype
    let : V.Characteristic := inferInstance
    let L := V.comap e.toMonoidHom
    have hL : L.Characteristic := by
      apply characteristic_iff_comap_eq.mpr
      intro f
      change (V.comap e.toMonoidHom).comap f.toMonoidHom = V.comap e.toMonoidHom
      let f' := (e.symm.trans f).trans e
      have heq : f'.toMonoidHom.comp e.toMonoidHom = e.toMonoidHom.comp f.toMonoidHom := by
        ext x
        simp [f']
      rw [comap_comap, ← heq, ← comap_comap,
        characteristic_iff_comap_eq.mp (inferInstance : V.Characteristic) f']
    have hLV : Nat.card L = Nat.card V := by
      change Nat.card (V.comap e.toMonoidHom) = Nat.card V
      rw [comap_equiv_eq_map_symm']
      exact (Nat.card_congr (e.symm.subgroupMap V).toEquiv).symm
    have hVc : Nat.card V = 4 := symmetric_four_klein_card
    exact ⟨L, hL, Or.inr (Or.inl (hLV.trans hVc))⟩

private theorem factor_by_characteristic_subgroup {N Q : Type} [Group N] [Group Q] [Finite Q]
    {E : FiniteGrp.{0}} (S : GroupExtension N E Q) (L : Subgroup S.rightHom.ker)
    [L.Characteristic] {l r k : ℕ} (hL : Nat.card L = l)
    (hE : Nat.card E = l * r) (hQ : r = k * Nat.card Q) :
    ∃ D : FiniteGrp.{0}, Nat.card D = r ∧
      ExtensionOfKernelOrder l D E ∧ ExtensionOfKernelOrder k Q D := by
  let K := S.rightHom.ker
  let L' : Subgroup E := L.map K.subtype
  let : L'.Normal := inferInstance
  have hl : Nat.card L' = l :=
    (Subgroup.card_subtype K L).trans hL
  have hle : L' ≤ K := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  let D := FiniteGrp.of (E ⧸ L')
  have hD : Nat.card D = r := by
    have h := L'.card_mul_index
    rw [L'.index_eq_card, hl, hE] at h
    exact Nat.eq_of_mul_eq_mul_left (hl ▸ Nat.card_pos (α := L')) h
  let M := K.map (QuotientGroup.mk' L')
  let : M.Normal := (inferInstance : K.Normal).map _ (QuotientGroup.mk'_surjective L')
  let e : (E ⧸ L') ⧸ M ≃* Q :=
    (QuotientGroup.quotientQuotientEquivQuotient L' K hle).trans
      (QuotientGroup.quotientKerEquivOfSurjective S.rightHom S.rightHom_surjective)
  have hM : Nat.card M = k := by
    have h := M.card_mul_index
    have hi := M.index_eq_card.trans (Nat.card_congr e.toEquiv)
    change Nat.card M * M.index = Nat.card D at h
    rw [hi, hD, hQ] at h
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h
  have hExt := @extensionOfKernelOrder_of_quotient D Q _ M (show M.Normal by infer_instance) e
  have hExt' := extensionOfKernelOrder_of_quotient (E := E) L' (MulEquiv.refl (E ⧸ L'))
  exact ⟨D, hD, hl ▸ hExt', hM ▸ hExt⟩

private theorem card_sylow_seven_of_surjective_to_eight {D Q : Type*} [Group D] [Finite D]
    [Group Q] [Finite Q] [Fact (Nat.Prime 7)]
    (f : D →* Q) (hf : Function.Surjective f) (hc : Nat.card (Sylow 7 Q) = 8)
    (hD : Nat.card D = 336 ∨ Nat.card D = 168) :
    Nat.card (Sylow 7 D) = 8 := by
  let P : Sylow 7 D := default
  have hidx : P.index ∣ 48 := by
    rcases hD with h | h
    · have hh := (sylow_card_index_of_card_eq_prime_pow_mul P
        (a := 1) (k := 48) h (by decide)).2
      rw [hh]
    · have hh := (sylow_card_index_of_card_eq_prime_pow_mul P
        (a := 1) (k := 24) h (by decide)).2
      rw [hh]
      decide
  have htest : ∀ d : Fin 49, d.val ∣ 48 → d.val ≡ 1 [MOD 7] →
      d.val = 1 ∨ d.val = 8 := by decide +kernel
  have hd := P.card_dvd_index.trans hidx
  have he := htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
    (card_sylow_modEq_one 7 D)
  change Nat.card (Sylow 7 D) = 1 ∨ Nat.card (Sylow 7 D) = 8 at he
  have hsurj : 8 ≤ Nat.card (Sylow 7 D) := hc ▸ Nat.card_le_card_of_surjective _
    (Sylow.mapSurjective_surjective hf 7)
  omega

/-- An order-12 or order-24 kernel reduces to a normal subgroup of order
three or a smaller kernel whose quotient has eight Sylow seven subgroups. -/
theorem order1344_kernel_twelve_or_twenty_four_descends {Q E : FiniteGrp.{0}} {k : ℕ}
    (hE : Nat.card E = 1344) (hQk : Nat.card Q * k = 1344)
    (hc : Nat.card (Sylow 7 Q) = 8) (hk : k = 12 ∨ k = 24)
    (hExt : ExtensionOfKernelOrder k Q E) :
    HasNormalPrime 3 E ∨
      (∃ D : FiniteGrp.{0}, Nat.card D = 336 ∧ Nat.card (Sylow 7 D) = 8 ∧
        ExtensionOfKernelOrder 4 D E) ∨
      (∃ D : FiniteGrp.{0}, Nat.card D = 168 ∧ Nat.card (Sylow 7 D) = 8 ∧
        ExtensionOfKernelOrder 8 D E) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨N, hN, ⟨S⟩⟩ := hExt
  let K := S.rightHom.ker
  have hK : Nat.card K = k := by
    change Nat.card S.rightHom.ker = k
    rw [← S.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv).symm.trans hN
  have hL : ∃ L : Subgroup K, L.Characteristic ∧
      (Nat.card L = 3 ∨ Nat.card L = 4 ∨ Nat.card L = 8) := by
    rcases hk with hk | hk
    · obtain ⟨L, hi, h⟩ := exists_characteristic_three_or_four_of_card_twelve (hK.trans hk)
      exact ⟨L, hi, h.imp id Or.inl⟩
    · exact exists_characteristic_of_card_twenty_four (hK.trans hk)
  obtain ⟨L, hi, hLc⟩ := hL
  let : L.Characteristic := hi
  have hQcases : Nat.card Q = 112 ∨ Nat.card Q = 56 := by
    rcases hk with rfl | rfl <;> omega
  rcases hLc with h | h | h
  · exact Or.inl ⟨L.map K.subtype, inferInstance, (Subgroup.card_subtype K L).trans h⟩
  · right; left
    have hF (c : ℕ) (hh : 336 = c * Nat.card Q) :
        ∃ D : FiniteGrp.{0}, Nat.card D = 336 ∧ Nat.card (Sylow 7 D) = 8 ∧
          ExtensionOfKernelOrder 4 D E := by
      obtain ⟨D, hD, hED, ⟨_, _, ⟨R⟩⟩⟩ :=
        factor_by_characteristic_subgroup S L h (by omega) hh
      exact ⟨D, hD, card_sylow_seven_of_surjective_to_eight
        R.rightHom R.rightHom_surjective hc (Or.inl hD), hED⟩
    rcases hQcases with hq | hq
    · exact hF 3 (by rw [hq])
    · exact hF 6 (by rw [hq])
  · right; right
    have hF (c : ℕ) (hh : 168 = c * Nat.card Q) :
        ∃ D : FiniteGrp.{0}, Nat.card D = 168 ∧ Nat.card (Sylow 7 D) = 8 ∧
          ExtensionOfKernelOrder 8 D E := by
      obtain ⟨D, hD, hED, ⟨_, _, ⟨R⟩⟩⟩ :=
        factor_by_characteristic_subgroup S L h (by omega) hh
      exact ⟨D, hD, card_sylow_seven_of_surjective_to_eight
        R.rightHom R.rightHom_surjective hc (Or.inr hD), hED⟩
    rcases hQcases with hq | hq
    · have hd : 8 ∣ Nat.card K := h.symm ▸ L.card_subgroup_dvd_card
      rw [hK] at hd
      rcases hk with hk | hk
      · exact ((by decide : ¬ 8 ∣ 12) (hk ▸ hd)).elim
      · exact ((by decide : 112 * 24 ≠ 1344) (by simpa only [hq, hk] using hQk)).elim
    · exact hF 3 (by rw [hq])

private theorem card_center_of_nonabelian_eight {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 8) (hab : ¬ IsMulCommutative G) : Nat.card (center G) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  let : Nontrivial (center G) := (IsPGroup.of_card (p := 2) (n := 3) hG).center_nontrivial
  have hZpos := Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial (center G))
  have hd : Nat.card (center G) ∣ 8 := hG ▸ (center G).card_subgroup_dvd_card
  have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
  have hc : Nat.card (center G) = 2 ∨ Nat.card (center G) = 4 ∨ Nat.card (center G) = 8 := by
    have htest : ∀ n : Fin 9, 1 < n.val → n.val ∣ 8 → n.val = 2 ∨ n.val = 4 ∨ n.val = 8 :=
      by decide +kernel
    exact htest ⟨_, Nat.lt_succ_of_le hle⟩ hZpos hd
  rcases hc with h | h | h
  · exact h
  · have hprod := (center G).card_mul_index
    rw [(center G).index_eq_card, h, hG] at hprod
    let : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card (p := 2) (by omega)
    exact (hab (isMulCommutative_of_isCyclic_quotient_center_self G)).elim
  · have hprod := (center G).card_mul_index
    rw [(center G).index_eq_card, h, hG] at hprod
    let : Subsingleton (G ⧸ center G) := (Nat.card_eq_one_iff_unique.mp (by omega)).1
    exact (hab (isMulCommutative_of_isCyclic_quotient_center_self G)).elim

/-- A nonabelian order-eight kernel factors through its characteristic center
of order two and a quotient kernel of order four. -/
theorem order1344_nonabelian_eight_factors {N Q : Type} [Group N] [Finite N] [Group Q] [Finite Q]
    {E : FiniteGrp.{0}} (S : GroupExtension N E Q) (hE : Nat.card E = 1344)
    (hQ : Nat.card Q = 168) (hN : Nat.card N = 8) (hab : ¬ IsMulCommutative N) :
    ∃ D : FiniteGrp.{0}, Nat.card D = 672 ∧
      ExtensionOfKernelOrder 2 D E ∧ ExtensionOfKernelOrder 4 Q D := by
  let K := S.rightHom.ker
  let e : N ≃* K := (MonoidHom.ofInjective S.inl_injective).trans
    (MulEquiv.subgroupCongr S.range_inl_eq_ker_rightHom)
  have hK : Nat.card K = 8 := (Nat.card_congr e.toEquiv).symm.trans hN
  have hnon : ¬ IsMulCommutative K := by
    intro hc
    exact hab ⟨⟨fun x y => e.injective (by rw [map_mul, map_mul, hc.is_comm.comm])⟩⟩
  exact factor_by_characteristic_subgroup S (center K)
    (card_center_of_nonabelian_eight hK hnon) hE (by rw [hQ])

end Erdos1160

/-- info: 'Erdos1160.order1344_nonabelian_eight_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1344_nonabelian_eight_factors

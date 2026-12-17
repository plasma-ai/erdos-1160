module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Erdos1160.NormalPrimeCoreCharacteristic
import all Erdos1160.OrderThreeHundredSixtySimpleSylowThree
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Normalizers of shared order-three subgroups at order 1440
-/

@[expose] public section

open Equiv

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

/-- A proper subgroup of a simple group of order 1440 has index at least seven. -/
theorem simple_order1440_index_ge_seven (hG : Nat.card G = 1440)
    (H : Subgroup G) (hH : H ≠ ⊤) : 7 ≤ H.index := by
  classical
  by_contra! hi
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => hH (top_le_iff.mp (h ▸ H.normalCore_le)))
  let u := MulAction.toPermHom G (G ⧸ H)
  have hu : Function.Injective u := (MonoidHom.ker_eq_bot_iff u).mp
    (H.normalCore_eq_ker.symm.trans hcore)
  let e : G ⧸ H ≃ Fin H.index :=
    (Finite.equivFin (G ⧸ H)).trans (finCongr H.index_eq_card.symm)
  let j : Fin H.index ↪ Fin 6 := Fin.castLEEmb (by omega)
  let f := (Perm.viaEmbeddingHom j).comp (e.permCongrHom.toMonoidHom.comp u)
  have hf : Function.Injective f :=
    (Perm.viaEmbeddingHom_injective j).comp (e.permCongrHom.injective.comp hu)
  have hd := Subgroup.card_dvd_of_injective f hf
  rw [hG, Nat.card_perm, Nat.card_fin] at hd
  exact (by decide : ¬ 1440 ∣ (6 : ℕ).factorial) hd

omit [Finite G] in
private theorem simple_order1440_proper_normalizer {D : Subgroup G}
    (hG : Nat.card G = 1440) (hD : 1 < Nat.card D) (hD' : Nat.card D < 1440) :
    Subgroup.normalizer (D : Set G) ≠ ⊤ := by
  intro h
  let : D.Normal := Subgroup.normalizer_eq_top_iff.mp h
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D with hbot | htop
  · rw [hbot, Subgroup.card_bot] at hD
    omega
  · rw [htop, Subgroup.card_top, hG] at hD'
    omega

private theorem simple_order1440_proper_card_le (hG : Nat.card G = 1440)
    (H : Subgroup G) (hH : H ≠ ⊤) : Nat.card H ≤ 205 := by
  have h := Nat.mul_le_mul_left (Nat.card H) (simple_order1440_index_ge_seven hG H hH)
  rw [H.card_mul_index, hG] at h
  omega

omit [IsSimpleGroup G] in
private theorem simple_order1440_five_not_dvd_normalizer_of_three
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 1440)
    (h5 : ∀ P : Sylow 5 G, Nat.card (Subgroup.normalizer (P : Set G)) = 40)
    (D : Subgroup G) (hD : Nat.card D = 3) :
    ¬ 5 ∣ Nat.card (Subgroup.normalizer (D : Set G)) := by
  classical
  let N := Subgroup.normalizer (D : Set G)
  intro hd
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := N) 5 hd
  let : IsCyclic D := isCyclic_of_prime_card hD
  let : Finite (MulAut D) := Finite.of_injective
    (fun e : MulAut D => (e : D → D)) DFunLike.coe_injective
  have hA : Nat.card (MulAut D) = 2 := by
    rw [IsCyclic.card_mulAut, hD]
    decide
  let f := D.normalizerMonoidHom
  have hy5 : orderOf (f y) ∣ 5 := (orderOf_map_dvd f y).trans (dvd_of_eq hy)
  have hy2 : orderOf (f y) ∣ 2 := (orderOf_dvd_natCard (f y)).trans (dvd_of_eq hA)
  have hyker : y ∈ f.ker := MonoidHom.mem_ker.mpr
    (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hy5 hy2)))
  have hyC : (y : G) ∈ Subgroup.centralizer (D : Set G) := by
    change y ∈ D.normalizerMonoidHom.ker at hyker
    rwa [Subgroup.normalizerMonoidHom_ker] at hyker
  let Y := Subgroup.zpowers (y : G)
  have hY : Nat.card Y = 5 := by
    change Nat.card (Subgroup.zpowers (y : G)) = 5
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hy]
  let P : Sylow 5 G := Sylow.ofCard Y (by rw [hY, hG]; decide +kernel)
  have hNY : Nat.card (Subgroup.normalizer (Y : Set G)) = 40 := h5 P
  have hYD : Y ≤ Subgroup.centralizer (D : Set G) := Subgroup.zpowers_le.mpr hyC
  have hDY := (Subgroup.le_centralizer_iff.mp hYD).trans (Subgroup.centralizer_le_normalizer _)
  exact (by decide : ¬ 3 ∣ 40) (by
    rw [← hD, ← hNY]
    exact Subgroup.card_dvd_of_le hDY)

private theorem simple_order1440_no_thirty_six_normalizer_of_characteristic_three
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 1440) {D : Subgroup G}
    (hN : Nat.card (Subgroup.normalizer (D : Set G)) = 36)
    (hchar : (D.subgroupOf (Subgroup.normalizer (D : Set G))).Characteristic)
    (T : Subgroup (Subgroup.normalizer (D : Set G))) [T.Normal] (hT : Nat.card T = 4) :
    False := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := Subgroup.normalizer (D : Set G)
  let K := T.map N.subtype
  let M := Subgroup.normalizer (K : Set G)
  have hKN : K ≤ N := Subgroup.map_subtype_le T
  have hK : Nat.card K = 4 := (Subgroup.card_map_of_injective N.subtype_injective).trans hT
  have hNM : N ≤ M := by
    apply (Subgroup.normal_subgroupOf_iff_le_normalizer hKN).mp
    change ((T.map N.subtype).comap N.subtype).Normal
    rw [Subgroup.comap_map_eq_self_of_injective N.subtype_injective]
    infer_instance
  have h36M : 36 ∣ Nat.card M := hN ▸ Subgroup.card_dvd_of_le hNM
  have h8M : 8 ∣ Nat.card M := Sylow.prime_pow_dvd_card_normalizer (p := 2) (n := 2)
    (by rw [hG]; decide) hK
  have hMproper : M ≠ ⊤ := simple_order1440_proper_normalizer hG
    (by rw [hK]; decide) (by rw [hK]; decide)
  have hMle := simple_order1440_proper_card_le hG M hMproper
  have hMpos : 0 < Nat.card M := Nat.card_pos
  have hMNnormal : (N.subgroupOf M).Normal := by
    obtain ⟨d, hd⟩ := Nat.lcm_dvd h36M h8M
    change Nat.card M = 72 * d at hd
    have hcases : Nat.card M = 72 ∨ Nat.card M = 144 := by omega
    have hN₀ : Nat.card (N.subgroupOf M) = 36 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNM).toEquiv).trans hN
    rcases hcases with hM72 | hM144
    · apply Subgroup.normal_of_index_eq_two
      have h := (N.subgroupOf M).card_mul_index
      rw [hN₀, hM72] at h
      omega
    · let K₀ := K.subgroupOf M
      let : K₀.Normal := Subgroup.normal_in_normalizer
      let π := QuotientGroup.mk' K₀
      have hK₀ : Nat.card K₀ = 4 :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe K.le_normalizer).toEquiv).trans hK
      have hQ : Nat.card (M ⧸ K₀) = 36 := by
        have h := Subgroup.card_eq_card_quotient_mul_card_subgroup K₀
        rw [hM144, hK₀] at h
        omega
      let N₀ := N.subgroupOf M
      let I := N₀.map π
      have hKN₀ : K₀ ≤ N₀ := fun _ h => hKN h
      have hpre : I.comap π = N₀ := by
        change (N₀.map (QuotientGroup.mk' K₀)).comap (QuotientGroup.mk' K₀) = N₀
        rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hKN₀]
      have hidx : I.index = 4 := by
        rw [← I.index_comap_of_surjective (QuotientGroup.mk'_surjective K₀), hpre]
        have h := N₀.card_mul_index
        change Nat.card N₀ = 36 at hN₀
        rw [hN₀, hM144] at h
        omega
      have hI : Nat.card I = 9 := by
        have h := I.card_mul_index
        rw [hidx, hQ] at h
        omega
      let P : Sylow 3 (M ⧸ K₀) := Sylow.ofCard I (by rw [hI, hQ]; decide +kernel)
      have hPidx : P.index = 4 := hidx
      have hc := card_sylow_modEq_one 3 (M ⧸ K₀)
      change Nat.card (Sylow 3 (M ⧸ K₀)) % 3 = 1 at hc
      have hdiv := P.card_dvd_index
      rw [hPidx] at hdiv
      have hle := Nat.le_of_dvd (by decide : 0 < 4) hdiv
      have hcases : Nat.card (Sylow 3 (M ⧸ K₀)) = 1 ∨
          Nat.card (Sylow 3 (M ⧸ K₀)) = 4 := by omega
      rcases hcases with h1 | h4
      · let : Subsingleton (Sylow 3 (M ⧸ K₀)) := Finite.card_le_one_iff_subsingleton.mp h1.le
        let : I.Normal := P.normal_of_subsingleton
        change N₀.Normal
        rw [← hpre]
        exact Subgroup.normal_comap π
      · obtain ⟨W, hWnormal, hW⟩ := exists_normal_four_of_four_sylow_three hQ P h4
        let : W.Normal := hWnormal
        let W₀ := W.comap π
        let L := W₀.map M.subtype
        have hLM : L ≤ M := Subgroup.map_subtype_le W₀
        have hML : M ≤ Subgroup.normalizer (L : Set G) := by
          apply (Subgroup.normal_subgroupOf_iff_le_normalizer hLM).mp
          change ((W₀.map M.subtype).comap M.subtype).Normal
          rw [Subgroup.comap_map_eq_self_of_injective M.subtype_injective]
          exact Subgroup.normal_comap π
        have hWi : W.index = 9 := by
          have h := W.card_mul_index
          rw [hW, hQ] at h
          omega
        have hW₀i : W₀.index = 9 :=
          (W.index_comap_of_surjective (QuotientGroup.mk'_surjective K₀)).trans hWi
        have hW₀ : Nat.card W₀ = 16 := by
          have h := W₀.card_mul_index
          rw [hW₀i, hM144] at h
          omega
        have hL : Nat.card L = 16 :=
          (Subgroup.card_map_of_injective M.subtype_injective).trans hW₀
        let F := Subgroup.normalizer (L : Set G)
        have hF32 : 32 ∣ Nat.card F := Sylow.prime_pow_dvd_card_normalizer (p := 2) (n := 4)
          (by rw [hG]; decide) hL
        have hF144 : 144 ∣ Nat.card F := hM144 ▸ Subgroup.card_dvd_of_le hML
        obtain ⟨a, ha⟩ := Nat.lcm_dvd hF32 hF144
        change Nat.card F = 288 * a at ha
        have hFproper : F ≠ ⊤ := simple_order1440_proper_normalizer hG
          (by rw [hL]; decide) (by rw [hL]; decide)
        have hFle := simple_order1440_proper_card_le hG F hFproper
        have hFpos : 0 < Nat.card F := Nat.card_pos
        omega
  have hMN : M ≤ Subgroup.normalizer (N : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNM).mp hMNnormal
  have hMD : M ≤ N := by
    apply Subgroup.le_normalizer_iff.mpr
    intro x hx d hd
    let e := N.normalizerMonoidHom ⟨x, hMN hx⟩
    have he := Subgroup.characteristic_iff_le_comap.mp hchar e
      (show (⟨d, D.le_normalizer hd⟩ : N) ∈ D.subgroupOf N from hd)
    exact he
  have hh := Subgroup.card_le_of_le hMD
  change Nat.card M ≤ Nat.card N at hh
  rw [hN] at hh
  obtain ⟨d, hd⟩ := Nat.lcm_dvd h36M h8M
  change Nat.card M = 72 * d at hd
  omega

/-- The normalizer of a shared order-three subgroup in a simple group of
order 1440 has order 72 or 144. -/
theorem simple_order1440_shared_three_normalizer_card
    [Fact (Nat.Prime 3)] [Fact (Nat.Prime 5)] (hG : Nat.card G = 1440)
    (h5 : ∀ P : Sylow 5 G, Nat.card (Subgroup.normalizer (P : Set G)) = 40)
    {P R : Sylow 3 G} (hPR : P ≠ R)
    (D : Subgroup G) (hD : Nat.card D = 3)
    (hDP : D ≤ (P : Subgroup G)) (hDR : D ≤ (R : Subgroup G)) :
    Nat.card (Subgroup.normalizer (D : Set G)) = 72 ∨
      Nat.card (Subgroup.normalizer (D : Set G)) = 144 := by
  classical
  let N := Subgroup.normalizer (D : Set G)
  have hP (S : Sylow 3 G) : Nat.card S = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 160) hG (by decide)).1
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hP P)
  let : IsMulCommutative R := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hP R)
  have hPN : (P : Subgroup G) ≤ N :=
    (Subgroup.le_centralizer_iff.mp (hDP.trans P.le_centralizer)).trans
      (Subgroup.centralizer_le_normalizer _)
  have hRN : (R : Subgroup G) ≤ N :=
    (Subgroup.le_centralizer_iff.mp (hDR.trans R.le_centralizer)).trans
      (Subgroup.centralizer_le_normalizer _)
  let P' := P.subtype hPN
  let R' := R.subtype hRN
  have hP' : Nat.card P' = 9 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPN).toEquiv).trans (hP P)
  have hR' : Nat.card R' = 9 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRN).toEquiv).trans (hP R)
  have hPR' : P' ≠ R' := fun h => hPR (Sylow.subtype_injective h)
  have hspos : 1 < Nat.card (Sylow 3 N) :=
    Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨P', R', hPR'⟩⟩
  have hs := card_sylow_modEq_one 3 N
  change Nat.card (Sylow 3 N) % 3 = 1 at hs
  have h4 : 4 ≤ Nat.card (Sylow 3 N) := by omega
  have hd := P'.card_dvd_index
  have hidx : 4 ≤ P'.index :=
    h4.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (P' : Subgroup N).index_ne_zero_of_finite) hd)
  have hprod := P'.card_mul_index
  rw [hP'] at hprod
  have hcardlo : 36 ≤ Nat.card N := by omega
  have hcardhi := simple_order1440_proper_card_le hG N
    (simple_order1440_proper_normalizer hG (by rw [hD]; decide) (by rw [hD]; decide))
  have hdiv : Nat.card N ∣ 1440 := hG ▸ N.card_subgroup_dvd_card
  have hn5 := simple_order1440_five_not_dvd_normalizer_of_three hG h5 D hD
  have hcases : ∀ n : Fin 206, n.val ∣ 1440 → 9 ∣ n.val → ¬ 5 ∣ n.val →
      36 ≤ n.val → n.val = 36 ∨ n.val = 72 ∨ n.val = 144 := by decide +kernel
  rcases hcases ⟨Nat.card N, by omega⟩ hdiv ⟨P'.index, hprod.symm⟩ hn5 hcardlo with hN | hN | hN
  · have hcount : Nat.card (Sylow 3 N) = 4 := by
      have hle := Nat.le_of_dvd (by omega : 0 < P'.index) hd
      change Nat.card N = 36 at hN
      omega
    obtain ⟨T, hTnormal, hT⟩ := exists_normal_four_of_four_sylow_three hN P' hcount
    let : T.Normal := hTnormal
    let D' := D.subgroupOf N
    have hD' : Nat.card D' = 3 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe D.le_normalizer).toEquiv).trans hD
    have hD'p : IsPGroup 3 D' := IsPGroup.of_card (n := 1) hD'
    let I := (P' : Subgroup N) ⊓ (R' : Subgroup N)
    have hIlt : I < (P' : Subgroup N) := lt_of_le_of_ne inf_le_left (fun he => by
      apply hPR'
      apply Sylow.ext
      have hle : (P' : Subgroup N) ≤ (R' : Subgroup N) := by
        rw [← he]
        exact inf_le_right
      exact Subgroup.eq_of_le_of_card_ge hle (hR'.trans hP'.symm).le)
    have hIcard : Nat.card I ≤ 3 := by
      have hlt := (Subgroup.card_lt_of_lt hIlt).trans_eq hP'
      have hdiv : Nat.card I ∣ 9 :=
        hP' ▸ Subgroup.card_dvd_of_le (show I ≤ (P' : Subgroup N) from inf_le_left)
      have hsmall : ∀ n : Fin 9, n.val ∣ 9 → n.val ≤ 3 := by decide +kernel
      exact hsmall ⟨Nat.card I, hlt⟩ hdiv
    have hDI : D' = I := Subgroup.eq_of_le_of_card_ge
      (le_inf (hD'p.le_sylow_of_normal P') (hD'p.le_sylow_of_normal R')) (by rw [hD']; exact hIcard)
    have hchar : D'.Characteristic := characteristic_of_contains_normal_p_subgroups D' hD'p
      (fun L hL hg => by
        let : L.Normal := hL
        rw [hDI]
        exact le_inf (hg.le_sylow_of_normal P') (hg.le_sylow_of_normal R'))
    exact (simple_order1440_no_thirty_six_normalizer_of_characteristic_three hG hN hchar T hT).elim
  · exact Or.inl hN
  · exact Or.inr hN

end Erdos1160

/-- info: 'Erdos1160.simple_order1440_shared_three_normalizer_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_order1440_shared_three_normalizer_card

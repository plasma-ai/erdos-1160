module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Erdos1160.NormalPrimeCoreCharacteristic
import all Erdos1160.OrderThreeHundredSixtySimpleSylowThree
import Mathlib.GroupTheory.IndexNormal

/-!
# Normalizers of shared order-three subgroups at order 720
-/

@[expose] public section

open Equiv

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

omit [Finite G] in
/-- Every permutation action of a simple group of order 720 has even image. -/
theorem simple_order720_sign_eq_one {X : Type*} [Fintype X] [DecidableEq X]
    (hG : Nat.card G = 720) (f : G →* Perm X) (x : G) : Perm.sign (f x) = 1 := by
  let s := Perm.sign.comp f
  have ht : s.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal s.ker with h | h
    · have hd := Subgroup.card_dvd_of_injective s ((MonoidHom.ker_eq_bot_iff s).mp h)
      rw [hG, Nat.card_eq_fintype_card, Fintype.card_units_int] at hd
      exact ((by decide : ¬ 720 ∣ 2) hd).elim
    · exact h
  exact MonoidHom.mem_ker.mp (show x ∈ s.ker by rw [ht]; exact Subgroup.mem_top x)

/-- A proper subgroup of a simple group of order 720 has index at least seven. -/
theorem simple_order720_index_ge_seven (hG : Nat.card G = 720)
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
  let v := f.codRestrict (alternatingGroup (Fin 6)) (fun x =>
    Perm.mem_alternatingGroup.mpr (simple_order720_sign_eq_one hG f x))
  have hv : Function.Injective v := fun x y h => hf (congrArg Subtype.val h)
  have hd := Subgroup.card_dvd_of_injective v hv
  rw [hG, nat_card_alternatingGroup, Nat.card_fin] at hd
  exact (by decide : ¬ 720 ∣ (6 : ℕ).factorial / 2) hd

omit [Finite G] in
private theorem simple_order720_proper_normalizer {D : Subgroup G}
    (hG : Nat.card G = 720) (hD : 1 < Nat.card D) (hD' : Nat.card D < 720) :
    Subgroup.normalizer (D : Set G) ≠ ⊤ := by
  intro h
  let : D.Normal := Subgroup.normalizer_eq_top_iff.mp h
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D with hbot | htop
  · rw [hbot, Subgroup.card_bot] at hD
    omega
  · rw [htop, Subgroup.card_top, hG] at hD'
    omega

private theorem simple_order720_proper_card_le (hG : Nat.card G = 720)
    (H : Subgroup G) (hH : H ≠ ⊤) : Nat.card H ≤ 102 := by
  have h := Nat.mul_le_mul_left (Nat.card H) (simple_order720_index_ge_seven hG H hH)
  rw [H.card_mul_index, hG] at h
  omega

omit [IsSimpleGroup G] in
private theorem simple_order720_five_not_dvd_normalizer_of_three
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 720) (hS : Nat.card (Sylow 5 G) = 36)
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
  have hNY : Nat.card (Subgroup.normalizer (Y : Set G)) = 20 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hS, hG] at h
    change Nat.card (Subgroup.normalizer (Y : Set G)) * 36 = 720 at h
    omega
  have hYD : Y ≤ Subgroup.centralizer (D : Set G) := Subgroup.zpowers_le.mpr hyC
  have hDY := (Subgroup.le_centralizer_iff.mp hYD).trans (Subgroup.centralizer_le_normalizer _)
  exact (by decide : ¬ 3 ∣ 20) (by
    rw [← hD, ← hNY]
    exact Subgroup.card_dvd_of_le hDY)

private theorem simple_order720_no_thirty_six_normalizer_of_characteristic_three
    (hG : Nat.card G = 720) {D : Subgroup G} (_hD : Nat.card D = 3)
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
  have hKp : IsPGroup 2 K := IsPGroup.of_card (n := 2) hK
  obtain ⟨U, hKU⟩ := hKp.exists_le_sylow
  have hU : Nat.card U = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul U (a := 4) (k := 45) hG (by decide)).1
  let K' := K.subgroupOf (U : Subgroup G)
  have hK' : Nat.card K' = 4 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKU).toEquiv).trans hK
  have hproper : K' < ⊤ := lt_of_le_of_ne le_top (fun h => by
    rw [h, Subgroup.card_top, hU] at hK'
    omega)
  let : Group.IsNilpotent U := U.isPGroup'.isNilpotent
  let V := Subgroup.normalizer (K' : Set U)
  have hlarge : 4 < Nat.card V := by
    rw [← hK']
    exact Subgroup.card_lt_of_lt (Group.normalizerCondition_of_isNilpotent K' hproper)
  obtain ⟨a, ha⟩ := (U.isPGroup'.to_subgroup V).exists_card_eq
  have ha3 : 3 ≤ a := by
    by_contra! h
    have hp : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [ha] at hlarge
    omega
  have h8 : 8 ∣ Nat.card V := ha ▸ pow_dvd_pow 2 ha3
  have hVle : V ≤ M.subgroupOf (U : Subgroup G) :=
    le_of_eq (Subgroup.subgroupOf_normalizer_eq hKU).symm
  have hdV := Subgroup.card_dvd_of_le (Subgroup.map_le_iff_le_comap.mpr hVle :
    V.map (U : Subgroup G).subtype ≤ M)
  rw [Subgroup.card_map_of_injective (U : Subgroup G).subtype_injective] at hdV
  have h36M : 36 ∣ Nat.card M := hN ▸ Subgroup.card_dvd_of_le hNM
  have hM72 : Nat.card M = 72 := by
    have hMproper : M ≠ ⊤ := simple_order720_proper_normalizer hG
      (by rw [hK]; decide) (by rw [hK]; decide)
    have hle := simple_order720_proper_card_le hG M hMproper
    have hpos : 0 < Nat.card M := Nat.card_pos
    obtain ⟨d, hd⟩ := Nat.lcm_dvd h36M (h8.trans hdV)
    change Nat.card M = 72 * d at hd
    omega
  have hind : (N.subgroupOf M).index = 2 := by
    have h := (N.subgroupOf M).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNM).toEquiv, hN, hM72] at h
    omega
  have hMN : M ≤ Subgroup.normalizer (N : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNM).mp (Subgroup.normal_of_index_eq_two hind)
  have hMD : M ≤ N := by
    apply Subgroup.le_normalizer_iff.mpr
    intro x hx d hd
    let e := N.normalizerMonoidHom ⟨x, hMN hx⟩
    have he := Subgroup.characteristic_iff_le_comap.mp hchar e
      (show (⟨d, D.le_normalizer hd⟩ : N) ∈ D.subgroupOf N from hd)
    exact he
  have hh := Subgroup.card_le_of_le hMD
  change Nat.card M ≤ Nat.card N at hh
  rw [hM72, hN] at hh
  omega

/-- A shared order-three subgroup in a simple group of order 720 has a
normalizer of order 72, once the Sylow-five count is thirty-six. -/
theorem simple_order720_shared_three_normalizer_card
    [Fact (Nat.Prime 3)] [Fact (Nat.Prime 5)] (hG : Nat.card G = 720)
    (hS : Nat.card (Sylow 5 G) = 36) {P R : Sylow 3 G} (hPR : P ≠ R)
    (D : Subgroup G) (hD : Nat.card D = 3)
    (hDP : D ≤ (P : Subgroup G)) (hDR : D ≤ (R : Subgroup G)) :
    Nat.card (Subgroup.normalizer (D : Set G)) = 72 := by
  classical
  let N := Subgroup.normalizer (D : Set G)
  have hP (S : Sylow 3 G) : Nat.card S = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 80) hG (by decide)).1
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
  have hcardhi := simple_order720_proper_card_le hG N
    (simple_order720_proper_normalizer hG (by rw [hD]; decide) (by rw [hD]; decide))
  have hdiv : Nat.card N ∣ 720 := hG ▸ N.card_subgroup_dvd_card
  have hn5 := simple_order720_five_not_dvd_normalizer_of_three hG hS D hD
  have hcases : ∀ n : Fin 103, n.val ∣ 720 → 9 ∣ n.val → ¬ 5 ∣ n.val →
      36 ≤ n.val → n.val = 36 ∨ n.val = 72 := by decide +kernel
  rcases hcases ⟨Nat.card N, by omega⟩ hdiv ⟨P'.index, hprod.symm⟩ hn5 hcardlo with hN | hN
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
    exact (simple_order720_no_thirty_six_normalizer_of_characteristic_three hG hD hN hchar T hT).elim
  · exact hN

end Erdos1160

/-- info: 'Erdos1160.simple_order720_shared_three_normalizer_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_order720_shared_three_normalizer_card

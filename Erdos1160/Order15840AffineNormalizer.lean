module

public import Erdos1160.Order15840LocalInvolutions
public import Erdos1160.Order7920FrobeniusModel
import all Erdos1160.ElevenCycleNormalizerTwelve
import Erdos1160.ThirdLayerCommutatorPairing
import all Erdos1160.Order1040SylowFixedPoints

@[expose] public section

open Subgroup MulAction Equiv

namespace Erdos1160.Order15840

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem local_five (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G)
    (Q : Sylow 5 (normalizer (P : Set G))) :
    Nat.card Q = 5 ∧ Nat.card (normalizer (Q : Set (normalizer (P : Set G)))) = 10 ∧
      Nat.card (Sylow 5 (normalizer (P : Set G))) = 11 := by
  let M := normalizer (P : Set G)
  have hm : Nat.card M = 110 := (eleven hG hns P).2.2
  have hq : Nat.card Q = 5 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 22) hm (by decide)).1
  let D := Q.toSubgroup.map M.subtype
  have hD : Nat.card D = 5 := (card_map_of_injective M.subtype_injective).trans hq
  let W := (Q.isPGroup'.map M.subtype).toSylow (show ¬ 5 ∣ D.index by rw [D.index_eq_card_div,hG,hD]; decide)
  let K := normalizer (Q : Set M)
  have hK : K.map M.subtype ≤ normalizer (W : Set G) := le_normalizer_map M.subtype
  have hd := card_dvd_of_le hK
  rw [card_map_of_injective M.subtype_injective,(five hG hns W).2.2] at hd
  have hn11 : ¬ 11 ∣ Nat.card K := by
    intro he
    have hh := he.trans hd
    rcases (five hG hns W).2.1 with h | h | h <;> rw [h] at hh <;> omega
  have hh := K.card_mul_index
  rw [← Q.card_eq_index_normalizer,hm] at hh
  have hd22 : Nat.card (Sylow 5 M) ∣ 22 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 22) hm (by decide)).2 ▸ Q.card_dvd_index
  have hs := (by decide : ∀ s ∈ (22 : ℕ).divisors, s ≡ 1 [MOD 5] → s = 1 ∨ s = 11)
    _ (Nat.mem_divisors.mpr ⟨hd22,by decide⟩) (card_sylow_modEq_one 5 M)
  rcases hs with h | h
  · rw [h,mul_one] at hh
    exact (hn11 (hh ▸ (by decide))).elim
  · rw [h] at hh
    exact ⟨hq,show Nat.card K = 10 by omega,h⟩

open Order7920 in
theorem normalizer_model (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G) :
    Nonempty (Order7920.CycleNormalizer ≃* normalizer (P : Set G)) := by
  classical
  let M := normalizer (P : Set G)
  have hm : Nat.card M = 110 := (eleven hG hns P).2.2
  let Q : Sylow 5 M := default
  obtain ⟨hq,hn,hcnt⟩ := local_five hG hns P Q
  let u := toPermHom M (Sylow 5 M)
  have hu : Function.Injective u := by
    apply u.ker_eq_bot_iff.mp
    have hle : u.ker ≤ normalizer (Q : Set M) := by
      intro v hv
      have he := congrArg (fun k : Perm (Sylow 5 M) => k Q) (MonoidHom.mem_ker.mp hv)
      exact Sylow.smul_eq_iff_mem_normalizer.mp he
    have hd : Nat.card u.ker ∣ 10 := hn ▸ card_dvd_of_le hle
    have h5 : ¬ 5 ∣ Nat.card u.ker := by
      intro he
      obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := u.ker) 5 he
      let Z := zpowers (z : M)
      have hZ : Nat.card Z = 5 := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe z).trans hz)
      let T : Sylow 5 M := Sylow.ofCard Z (hZ.trans (hq.symm.trans Q.card_eq_multiplicity))
      have hall (R : Sylow 5 M) : T = R := by
        have hf := congrArg (fun k : Perm (Sylow 5 M) => k R) (MonoidHom.mem_ker.mp z.property)
        have hTR : T.toSubgroup ≤ normalizer (R : Set M) := zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp hf)
        have hh := T.isPGroup'.inf_normalizer_sylow R
        rw [inf_of_le_left hTR] at hh
        exact Sylow.ext (T.is_maximal' R.isPGroup' (hh.le.trans inf_le_right)).symm
      let : Subsingleton (Sylow 5 M) := ⟨fun x y => (hall x).symm.trans (hall y)⟩
      have hone : Nat.card (Sylow 5 M) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr inferInstance
      rw [show Nat.card (Sylow 5 M) = 11 from hcnt] at hone
      omega
    rcases (by decide : ∀ k ∈ (10 : ℕ).divisors, ¬ 5 ∣ k → k = 1 ∨ k = 2) _
        (Nat.mem_divisors.mpr ⟨hd,by decide⟩) h5 with h | h
    · exact Subgroup.card_eq_one.mp h
    · obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := u.ker) 2 (dvd_of_eq h.symm)
      exact (no_central_involution hG hns P (z : M) ((Subgroup.orderOf_coe z).trans hz)
        (normal_card_two_le_center u.ker h z.property)).elim
  let e := (Finite.equivFin (Sylow 5 M)).trans (finCongr hcnt)
  let emb := Perm.viaEmbeddingHom (Fin.castLEEmb (by decide : 11 ≤ 12))
  let f₀ := emb.comp (e.permCongrHom.toMonoidHom.comp u)
  have h₀ : Function.Injective f₀ := (Perm.viaEmbeddingHom_injective _).comp (e.permCongrHom.injective.comp hu)
  let B := P.toSubgroup.subgroupOf M
  have hB : Nat.card B = 11 := (Nat.card_congr (subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv).trans (eleven hG hns P).1
  let : B.Normal := Subgroup.normal_in_normalizer
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := B) 11 (by rw [hB])
  have hz' := (Subgroup.orderOf_coe z).trans hz
  have hzp : zpowers (z : M) = B := eq_of_le_of_card_ge (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers,hz',hB])
  have htype := cycleType_order_prime_on_succ (f₀ (z : M)) ((orderOf_injective f₀ h₀ _).trans hz')
  obtain ⟨a,ha⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr (htype.trans (cycleType_order_prime_on_succ cycle cycle_order).symm))
  let f := (MulAut.conj a).toMonoidHom.comp f₀
  have hf := (MulAut.conj a).injective.comp h₀
  have hmap : B.map f = zpowers cycle := by rw [← hzp,MonoidHom.map_zpowers,show f (z : M) = cycle from ha]
  have hle : f.range ≤ CycleNormalizer := by
    have hh := Subgroup.le_normalizer_map f (H := B)
    rw [hmap,B.normalizer_eq_top,← MonoidHom.range_eq_map] at hh
    exact hh
  let j := f.codRestrict CycleNormalizer (fun x => hle ⟨x,rfl⟩)
  have hj : Function.Injective j := fun _ _ hh => hf (congrArg Subtype.val hh)
  let K := j.range
  have hk : Nat.card K = 110 := (Nat.card_congr (MonoidHom.ofInjective hj).toEquiv).symm.trans hm
  have hC : Nat.card (zpowers cycle) = 11 := (Nat.card_zpowers _).trans cycle_order
  have hN : Nat.card CycleNormalizer ∣ 110 := card_normalizer_of_prime_cycle_dvd (zpowers cycle) hC
  have ht : K = ⊤ := eq_of_le_of_card_ge le_top (by
    rw [card_top,hk]
    exact Nat.le_of_dvd (by decide) hN)
  exact ⟨(Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr ht.symm)).trans (MonoidHom.ofInjective hj).symm⟩

end Erdos1160.Order15840

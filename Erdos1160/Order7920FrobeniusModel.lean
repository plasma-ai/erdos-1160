module

public import Erdos1160.Order7920LocalAction
public import Erdos1160.PrimeCycleNormalizer
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.IndexNormal

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order7920

abbrev Twelve := Perm (Fin 12)

noncomputable def cycle : Twelve := Perm.viaEmbeddingHom (Fin.castLEEmb (by decide : 11 ≤ 12)) (finRotate 11)

theorem cycle_order : orderOf cycle = 11 := by
  have h := orderOf_injective (Perm.viaEmbeddingHom (Fin.castLEEmb (by decide : 11 ≤ 12)))
    (Perm.viaEmbeddingHom_injective _) (finRotate 11)
  rw [← (finRotate 11).lcm_cycleType, cycleType_finRotate_of_le (by decide)] at h
  simpa [cycle] using h

abbrev CycleNormalizer := normalizer (zpowers cycle : Set Twelve)
abbrev FrobeniusModel := closure {v : CycleNormalizer | v ^ 55 = 1}

theorem normalizer_model (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 7920)
    (P : Sylow 11 G) : Nonempty (FrobeniusModel ≃* normalizer (P : Set G)) := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let M := normalizer (P : Set G)
  have hm : Nat.card M = 55 := (eleven G hg P).2.2.1
  let Q : Sylow 5 M := default
  have hq : Nat.card Q = 5 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 11) hm (by decide)).1
  have hn := five_self_normalizing G hg P Q
  have hcnt : Nat.card (Sylow 5 M) = 11 := by
    rw [Q.card_eq_index_normalizer,hn,Q.toSubgroup.index_eq_card_div,hm,hq]
  let u := toPermHom M (Sylow 5 M)
  have hu : Function.Injective u := by
    apply u.ker_eq_bot_iff.mp
    have hs : u.ker ≤ Q.toSubgroup := by
      intro v hv
      have he := congrArg (fun k : Perm (Sylow 5 M) => k Q) (MonoidHom.mem_ker.mp hv)
      exact hn ▸ Sylow.smul_eq_iff_mem_normalizer.mp he
    have hd : Nat.card u.ker ∣ 5 := by simpa only [hq] using card_dvd_of_le hs
    apply Subgroup.card_eq_one.mp
    apply ((Nat.dvd_prime Nat.prime_five).mp hd).resolve_right
    intro he
    have heq := eq_of_le_of_card_ge hs (he.trans hq.symm).ge
    have htop : normalizer (Q : Set M) = ⊤ := by
      have hn' : Q.toSubgroup.Normal := heq ▸ (inferInstance : u.ker.Normal)
      exact Q.toSubgroup.normalizer_eq_top
    have hh := congrArg (fun H : Subgroup M => Nat.card H) (hn.symm.trans htop)
    change Nat.card Q = Nat.card (⊤ : Subgroup M) at hh
    rw [hq,card_top,hm] at hh
    contradiction
  let e := (Finite.equivFin (Sylow 5 M)).trans (finCongr hcnt)
  let emb := Perm.viaEmbeddingHom (Fin.castLEEmb (by decide : 11 ≤ 12))
  let f₀ := emb.comp (e.permCongrHom.toMonoidHom.comp u)
  have h₀ : Function.Injective f₀ := (Perm.viaEmbeddingHom_injective _).comp (e.permCongrHom.injective.comp hu)
  let B := P.toSubgroup.subgroupOf M
  have hB : Nat.card B = 11 := (Nat.card_congr (subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv).trans (eleven G hg P).1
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
  have hk : Nat.card K = 55 := (Nat.card_congr (MonoidHom.ofInjective hj).toEquiv).symm.trans hm
  have hC : Nat.card (zpowers cycle) = 11 := (Nat.card_zpowers _).trans cycle_order
  have hN : Nat.card CycleNormalizer ∣ 110 := card_normalizer_of_prime_cycle_dvd (zpowers cycle) hC
  have hidx : K.index ∣ 2 := by
    have hh := K.card_mul_index
    rw [hk] at hh
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 55)).mp (hh.symm ▸ hN)
  let : K.Normal := ((Nat.dvd_prime Nat.prime_two).mp hidx).elim normal_of_index_eq_one normal_of_index_eq_two
  have he : FrobeniusModel = K := by
    apply le_antisymm
    · apply (closure_le K).mpr
      intro x hx
      let q := QuotientGroup.mk' K
      have hp : q x ^ 55 = 1 := by rw [← map_pow,(show x^55 = 1 from hx),map_one]
      have hd : orderOf (q x) ∣ 2 := (_root_.orderOf_dvd_natCard (q x)).trans (K.index_eq_card ▸ hidx)
      exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
        (by decide : Nat.Coprime 55 2) (orderOf_dvd_of_pow_eq_one hp) hd))
    · intro x hx
      apply subset_closure
      exact orderOf_dvd_iff_pow_eq_one.mp (hk ▸ K.orderOf_dvd_natCard hx)
  exact ⟨(MulEquiv.subgroupCongr he).trans (MonoidHom.ofInjective hj).symm⟩

end Erdos1160.Order7920

module

public import Erdos1160.Order8064Seven
import all Erdos1160.SimplePrimeGenerationRank

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order8064

theorem exists_model {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 8064) (s : Ambient) (hs : orderOf s = 7)
    (htype : s.cycleType = Multiset.replicate 3 7) :
    let C := zpowers s
    let N := normalizer (C : Set Ambient)
    ∃ (Y : Sylow 3 N) (t : N) (x : Ambient), orderOf x = 7 ∧
      Nonempty (G ≃* ↥(((C ⊔ Y.toSubgroup.map N.subtype) ⊔ zpowers (t : Ambient)) ⊔ zpowers x)) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 7 G := default
  have hp : Nat.card P = 7 := (sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 1) (k := 1152) hg (by decide)).1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hp])
  have hz' : orderOf (z : G) = 7 := (Subgroup.orderOf_coe z).trans hz
  have hzp : zpowers (z : G) = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    (by rw [Nat.card_zpowers, hz', hp])
  obtain ⟨f₀, hf₀, htypes⟩ := exists_action hg
  obtain ⟨a, ha⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr ((htypes z hz').trans htype.symm))
  let f := (MulAut.conj a).toMonoidHom.comp f₀
  have hf : Function.Injective f := (MulAut.conj a).injective.comp hf₀
  have hzF : f z = s := ha
  let C := zpowers s
  let N := normalizer (C : Set Ambient)
  let M := normalizer (P : Set G)
  have hC : P.toSubgroup.map f = C := by rw [← hzp, MonoidHom.map_zpowers, hzF]
  have hm := normalizer_card hg P f hf s hs htype hC
  change Nat.card M = 126 at hm
  have hMN : M.map f ≤ N := by
    change M.map f ≤ normalizer (C : Set Ambient)
    rw [← hC]
    exact Subgroup.le_normalizer_map f
  let j := (f.comp M.subtype).codRestrict N (fun v => hMN (mem_map_of_mem f v.property))
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  let Q : Sylow 3 M := default
  have hq : Nat.card Q = 9 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 14) hm (by decide)).1
  let D := Q.toSubgroup.map j
  have hD : Nat.card D = 9 := (card_map_of_injective hj).trans hq
  have hidx : ¬3 ∣ D.index := by
    intro he
    have hd : 27 ∣ Nat.card N := by
      rw [← D.card_mul_index, hD]
      exact Nat.mul_dvd_mul_left 9 he
    exact (by decide : ¬27 ∣ 12348) (hd.trans (normalizer_bounds s hs htype).1)
  let Y := (Q.isPGroup'.map j).toSylow hidx
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := M) 2 (by rw [hm]; decide)
  let B := Q.toSubgroup.map M.subtype
  let K := (P.toSubgroup ⊔ B) ⊔ zpowers (t : G)
  have hPK : P.toSubgroup ≤ K := le_sup_left.trans le_sup_left
  have hBK : B ≤ K := le_sup_right.trans le_sup_left
  have htk : zpowers (t : G) ≤ K := le_sup_right
  have hKM : K ≤ M := sup_le (sup_le Subgroup.le_normalizer (by
    rintro _ ⟨w, _, rfl⟩
    exact w.property)) (zpowers_le.mpr t.property)
  have hk7 : 7 ∣ Nat.card K := hp ▸ card_dvd_of_le hPK
  have hk9 : 9 ∣ Nat.card K := ((card_map_of_injective M.subtype_injective).trans hq : Nat.card B = 9) ▸ card_dvd_of_le hBK
  have hk2 : 2 ∣ Nat.card K := ((Subgroup.orderOf_coe t).trans ht) ▸ K.orderOf_dvd_natCard (htk (mem_zpowers _))
  have hk126 : 126 ∣ Nat.card K := (by decide : Nat.Coprime 63 2).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 7 9).mul_dvd_of_dvd_of_dvd hk7 hk9) hk2
  have hk : K = M := eq_of_le_of_card_ge hKM (hm ▸ Nat.le_of_dvd Nat.card_pos hk126)
  have hMtop : M ≠ ⊤ := by intro he; rw [he, card_top, hg] at hm; contradiction
  obtain ⟨x, hx, hxn⟩ := prime_order_outside (by decide : Nat.Prime 7) (z : G) hz' M hMtop
  let L := M ⊔ zpowers x
  have htop : L = ⊤ := by
    by_contra hne
    have hi := nine_lt_index hg L hne
    have hlarge := card_mul_prime_le_of_adjoin (by decide : Nat.Prime 7) (show M ≤ L from le_sup_left)
      hx hxn ((show zpowers x ≤ L from le_sup_right) (mem_zpowers x))
    rw [hm] at hlarge
    have hb := Nat.mul_le_mul hlarge (show 10 ≤ L.index from hi)
    rw [L.card_mul_index, hg] at hb
    omega
  have hB : B.map f = Y.toSubgroup.map N.subtype := by
    change (Q.toSubgroup.map M.subtype).map f = (Q.toSubgroup.map j).map N.subtype
    rw [Subgroup.map_map, Subgroup.map_map]
    rfl
  refine ⟨Y, j t, f x, (orderOf_injective f hf x).trans hx, ?_⟩
  have himg : f.range = ((C ⊔ Y.toSubgroup.map N.subtype) ⊔ zpowers ((j t : N) : Ambient)) ⊔ zpowers (f x) := by
    rw [← Subgroup.map_top, ← htop]
    change (M ⊔ zpowers x).map f = _
    rw [congrArg (fun U : Subgroup G => (U ⊔ zpowers x).map f) hk.symm]
    change (((P.toSubgroup ⊔ B) ⊔ zpowers (t : G)) ⊔ zpowers x).map f = _
    rw [Subgroup.map_sup, Subgroup.map_sup, Subgroup.map_sup, hC, hB, MonoidHom.map_zpowers, MonoidHom.map_zpowers]
    rfl
  exact ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr himg)⟩

end Erdos1160.Order8064

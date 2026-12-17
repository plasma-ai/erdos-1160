module

public import Erdos1160.Order32256Degree
import all Erdos1160.SimplePrimeGenerationRank

@[expose] public section

open Equiv Subgroup MulAction
open Erdos1160.Order8064 (Ambient)

namespace Erdos1160.Order32256

theorem overgroup_card {G : Type} [Group G] [Finite G] [IsSimpleGroup G] [Fact (Nat.Prime 7)]
    (hg : Nat.card G = 32256) (P : Sylow 7 G) (J : Subgroup G)
    (hle : normalizer (P : Set G) ≤ J) (hne : J ≠ ⊤)
    (hm : Nat.card (normalizer (P : Set G)) = 14 ∨ Nat.card (normalizer (P : Set G)) = 63) :
    Nat.card J = 14 ∨ Nat.card J = 63 ∨ Nat.card J = 112 ∨ Nat.card J = 504 ∨ Nat.card J = 896 := by
  let M := normalizer (P : Set G)
  have hP := P.le_normalizer.trans hle
  let R := P.subtype hP
  have hRN : normalizer (R : Set J) = M.subgroupOf J := (subgroupOf_normalizer_eq hP).symm
  have he := (normalizer (R : Set J)).card_mul_index
  rw [← R.card_eq_index_normalizer, hRN, Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv] at he
  have hd := J.card_subgroup_dvd_card
  rw [hg] at hd
  have hl := nine_lt_index hg J hne
  have hr := J.card_mul_index.trans hg
  have htest : ∀ k ∈ (32256 : ℕ).divisors, k * 10 ≤ 32256 →
      ((14 ∣ k ∧ k / 14 ≡ 1 [MOD 7]) ∨ (63 ∣ k ∧ k / 63 ≡ 1 [MOD 7])) →
      k = 14 ∨ k = 63 ∨ k = 112 ∨ k = 504 ∨ k = 896 := by decide +kernel
  apply htest _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) ((Nat.mul_le_mul_left _ hl).trans_eq hr)
  rcases hm with h | h
  · left
    rw [h] at he
    exact ⟨⟨_,he.symm⟩,by rw [show Nat.card J / 14 = Nat.card (Sylow 7 J) by omega]; exact card_sylow_modEq_one 7 J⟩
  · right
    rw [h] at he
    exact ⟨⟨_,he.symm⟩,by rw [show Nat.card J / 63 = Nat.card (Sylow 7 J) by omega]; exact card_sylow_modEq_one 7 J⟩

theorem two_partners {G : Type} [Group G] [Finite G] [IsSimpleGroup G] [Fact (Nat.Prime 7)]
    (hg : Nat.card G = 32256) (P : Sylow 7 G) (z : G) (hz : orderOf z = 7)
    (hm : Nat.card (normalizer (P : Set G)) = 14 ∨ Nat.card (normalizer (P : Set G)) = 63) :
    ∃ u x : G, ((normalizer (P : Set G) ⊔ zpowers u) ⊔ zpowers x) = ⊤ := by
  let M := normalizer (P : Set G)
  have hpartner : ∃ u : G, (Nat.card M = 14 ∧ orderOf u = 3) ∨ (Nat.card M = 63 ∧ orderOf u = 2) := by
    rcases hm with h | h
    · obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hg]; decide)
      exact ⟨u,Or.inl ⟨h,hu⟩⟩
    · obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hg]; decide)
      exact ⟨u,Or.inr ⟨h,hu⟩⟩
  obtain ⟨u, hu⟩ := hpartner
  let J := M ⊔ zpowers u
  by_cases ht : J = ⊤
  · exact ⟨u,1,by change J ⊔ _ = ⊤; rw [ht,top_sup_eq]⟩
  have hJ := overgroup_card hg P J le_sup_left ht hm
  have hd := card_dvd_of_le (show M ≤ J from le_sup_left)
  have hd' := J.orderOf_dvd_natCard (show u ∈ J from (show zpowers u ≤ J from le_sup_right) (mem_zpowers u))
  have hc : Nat.card J = 504 := by
    rcases hu with ⟨hm,hu⟩ | ⟨hm,hu⟩ <;> rw [hm] at hd <;> rw [hu] at hd' <;> omega
  obtain ⟨x,hx,hn⟩ := prime_order_outside Nat.prime_seven z hz J ht
  refine ⟨u,x,?_⟩
  let L := J ⊔ zpowers x
  change L = ⊤
  by_contra hn'
  have hL := overgroup_card hg P L ((show M ≤ J from le_sup_left).trans le_sup_left) hn' hm
  have hbig := card_mul_prime_le_of_adjoin Nat.prime_seven (show J ≤ L from le_sup_left)
    hx hn ((show zpowers x ≤ L from le_sup_right) (mem_zpowers x))
  rw [hc] at hbig
  omega

abbrev Mark (s : Ambient) := Sylow 3 (normalizer (zpowers s : Set Ambient)) ⊕
  normalizer (zpowers s : Set Ambient)

noncomputable def markGroup (s : Ambient) (b : Mark s) : Subgroup Ambient :=
  let N := normalizer (zpowers s : Set Ambient)
  zpowers s ⊔ match b with
    | Sum.inl Y => Y.toSubgroup.map N.subtype
    | Sum.inr t => zpowers (t : Ambient)

theorem exists_model {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 32256) (s : Ambient) (hs : orderOf s = 7)
    (htype : s.cycleType = Multiset.replicate 3 7) :
    ∃ (b : Mark s) (u x : Ambient),
      Nonempty (G ≃* ↥((markGroup s b ⊔ zpowers u) ⊔ zpowers x)) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 7 G := default
  have hp : Nat.card P = 7 := (sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 1) (k := 4608) hg (by decide)).1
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
  obtain ⟨u,x,ht⟩ := two_partners hg P (z : G) hz' hm
  have hMN : M.map f ≤ N := by
    change M.map f ≤ normalizer (C : Set Ambient)
    rw [← hC]
    exact Subgroup.le_normalizer_map f
  let j := (f.comp M.subtype).codRestrict N (fun v => hMN (mem_map_of_mem f v.property))
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  have hmark : ∃ b : Mark s, M.map f = markGroup s b := by
    rcases hm with hm | hm
    · obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := M) 2 (by rw [show Nat.card M = 14 from hm]; decide)
      let K := P.toSubgroup ⊔ zpowers (t : G)
      have hle : K ≤ M := sup_le P.le_normalizer (zpowers_le.mpr t.property)
      have h7 := hp ▸ card_dvd_of_le (show P.toSubgroup ≤ K from le_sup_left)
      have h2 := K.orderOf_dvd_natCard (show (t : G) ∈ K from (show zpowers (t : G) ≤ K from le_sup_right) (mem_zpowers _))
      rw [Subgroup.orderOf_coe,ht] at h2
      have h14 := (by decide : Nat.Coprime 7 2).mul_dvd_of_dvd_of_dvd h7 h2
      have hk : K = M := eq_of_le_of_card_ge hle (hm ▸ Nat.le_of_dvd Nat.card_pos h14)
      refine ⟨Sum.inr (j t),?_⟩
      change M.map f = C ⊔ zpowers (f (t : G))
      calc
        M.map f = K.map f := congrArg (Subgroup.map f) hk.symm
        _ = _ := by change (P.toSubgroup ⊔ zpowers (t : G)).map f = _; rw [Subgroup.map_sup,MonoidHom.map_zpowers,hC]
    · let Q : Sylow 3 M := default
      have hq : Nat.card Q = 9 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 7) hm (by decide)).1
      let D := Q.toSubgroup.map j
      have hD : Nat.card D = 9 := (card_map_of_injective hj).trans hq
      have hidx : ¬3 ∣ D.index := by
        intro he
        have hd : 27 ∣ Nat.card N := by
          rw [← D.card_mul_index,hD]
          exact Nat.mul_dvd_mul_left 9 he
        exact (by decide : ¬27 ∣ 12348) (hd.trans (Order8064.normalizer_bounds s hs htype).1)
      let Y := (Q.isPGroup'.map j).toSylow hidx
      let B := Q.toSubgroup.map M.subtype
      let K := P.toSubgroup ⊔ B
      have hle : K ≤ M := sup_le P.le_normalizer (by rintro _ ⟨w,_,rfl⟩; exact w.property)
      have h7 := hp ▸ card_dvd_of_le (show P.toSubgroup ≤ K from le_sup_left)
      have h9 := ((card_map_of_injective M.subtype_injective).trans hq : Nat.card B = 9) ▸
        card_dvd_of_le (show B ≤ K from le_sup_right)
      have h63 := (by decide : Nat.Coprime 7 9).mul_dvd_of_dvd_of_dvd h7 h9
      have hk : K = M := eq_of_le_of_card_ge hle (hm ▸ Nat.le_of_dvd Nat.card_pos h63)
      have hB : B.map f = Y.toSubgroup.map N.subtype := by
        change (Q.toSubgroup.map M.subtype).map f = (Q.toSubgroup.map j).map N.subtype
        rw [Subgroup.map_map,Subgroup.map_map]
        rfl
      refine ⟨Sum.inl Y,?_⟩
      change M.map f = C ⊔ Y.toSubgroup.map N.subtype
      calc
        M.map f = K.map f := congrArg (Subgroup.map f) hk.symm
        _ = _ := by change (P.toSubgroup ⊔ B).map f = _; rw [Subgroup.map_sup,hC,hB]
  obtain ⟨b,hb⟩ := hmark
  refine ⟨b,f u,f x,⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr ?_)⟩⟩
  rw [← Subgroup.map_top,← ht,Subgroup.map_sup,Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers,hb]

end Erdos1160.Order32256

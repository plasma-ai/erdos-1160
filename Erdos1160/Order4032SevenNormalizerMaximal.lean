module

public import Erdos1160.SylowCore
import Erdos1160.OrderOneHundredTwelveSylow
import Erdos1160.SevenReflectionObstruction
import all Erdos1160.OrderFiveHundredFourSimpleIndex
import all Erdos1160.Order1260SimpleDivisors

/-! # Maximality of a Sylow seven normalizer at simple order 4032 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem seven_normalizer_no_perm_eight {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 4032) (hs : Nat.card (Sylow 7 G) = 288)
    (f : G →* Perm (Fin 8)) (hf : Function.Injective f) : False := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := Classical.choice inferInstance
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 576) hG (by decide)).1
  let C := (P : Subgroup G).map f
  have hC : Nat.card C = 7 := (Subgroup.card_map_of_injective hf).trans hP
  let M := Subgroup.normalizer (P : Set G)
  let N := Subgroup.normalizer (C : Set (Perm (Fin 8)))
  let s := Perm.sign.comp N.subtype
  have hle : M.map f ≤ N := Subgroup.le_normalizer_map f
  let v : M →* N := (f.comp M.subtype).codRestrict N fun x =>
    hle ⟨x, x.property, rfl⟩
  let w : M →* s.ker := v.codRestrict s.ker fun x =>
    (MonoidHom.mem_ker).mpr (sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) f x)
  have hw : Function.Injective w := by
    intro x y h
    apply Subtype.ext
    apply hf
    exact congrArg (fun x : s.ker => ((x : N) : Perm (Fin 8))) h
  have hd : Nat.card M ∣ 21 :=
    (Subgroup.card_dvd_of_injective w hw).trans
      (card_even_normalizer_order_seven_perm_eight_dvd C hC)
  have h := M.card_mul_index
  rw [← P.card_eq_index_normalizer, hs, hG] at h
  have h14 : Nat.card M = 14 := by omega
  rw [h14] at hd
  exact (by decide : ¬ 14 ∣ 21) hd

private theorem seven_normalizer_index_ge_nine {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 4032)
    (hs : Nat.card (Sylow 7 G) = 288) (H : Subgroup G) (hH : H ≠ ⊤) : 9 ≤ H.index := by
  by_contra! hi
  have hcore : H.normalCore = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right fun h =>
      hH (top_le_iff.mp (h ▸ H.normalCore_le))
  have ha : Function.Injective (MulAction.toPermHom G (G ⧸ H)) :=
    (MonoidHom.ker_eq_bot_iff _).mp (H.normalCore_eq_ker.symm.trans hcore)
  let e : G ⧸ H ≃ Fin H.index := (Finite.equivFin _).trans (finCongr H.index_eq_card.symm)
  let j : Fin H.index ↪ Fin 8 := Fin.castLEEmb (by omega)
  let b := (Perm.viaEmbeddingHom j).comp e.permCongrHom.toMonoidHom
  have hb : Function.Injective b :=
    (Perm.viaEmbeddingHom_injective j).comp e.permCongrHom.injective
  exact seven_normalizer_no_perm_eight hG hs (b.comp (MulAction.toPermHom G (G ⧸ H)))
    (hb.comp ha)

private theorem order112_no_self_centralizing_seven {J : Type*} [Group J] [Finite J]
    [Fact (Nat.Prime 7)] (hJ : Nat.card J = 112) (R : Sylow 7 J)
    (hC : centralizer (R : Set J) ≤ R.toSubgroup) (hs : Nat.card (Sylow 7 J) = 8) : False := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases order_one_hundred_twelve_sylow_or_dihedral_action hJ with
    ⟨D, hDn, hD⟩ | ⟨T, hTn⟩ | ⟨K, τ, σ, hK, hτ, hσ, hconj⟩
  · let V : Sylow 7 J := Sylow.ofCard D (by rw [hD, hJ]; decide +kernel)
    let _ := Sylow.unique_of_normal V hDn
    have h := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 7 J))
    omega
  · let : T.toSubgroup.Normal := hTn
    have hT : Nat.card T = 16 :=
      (sylow_card_index_of_card_eq_prime_pow_mul T (a := 4) (k := 7) hJ (by decide)).1
    have hR : Nat.card R = 7 :=
      (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 16) hJ (by decide)).1
    let c : R →* MulAut T := MulAut.conjNormal.comp R.toSubgroup.subtype
    let : MulDistribMulAction R T := MulDistribMulAction.compHom T c
    have hsmul (r : R) (t : T) : ((r • t : T) : J) = (r : J) * t * (r : J)⁻¹ :=
      MulAut.conjNormal_apply (r : J) t
    let F := FixedPoints.subgroup R T
    have hd : Disjoint T.toSubgroup R.toSubgroup :=
      disjoint_of_coprime_natCard (by rw [hT, hR]; decide)
    have hF : F = ⊥ := by
      apply bot_unique
      intro x hx
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      apply Subgroup.disjoint_def.mp hd x.property
      apply hC
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have hfix : (⟨y, hy⟩ : R) • x = x := hx ⟨y, hy⟩
      exact mul_inv_eq_iff_eq_mul.mp ((hsmul ⟨y, hy⟩ x).symm.trans
        (congrArg (fun t : T => (t : J)) hfix))
    have hm : Nat.card T ≡ Nat.card F [MOD 7] := R.isPGroup'.card_modEq_card_fixedPoints T
    rw [hT, hF, Subgroup.card_bot] at hm
    exact (by decide : ¬ 16 ≡ 1 [MOD 7]) hm
  · exact no_dihedral_seven_action_on_eight hK hτ hσ hconj

/-- A self-centralizing Sylow seven has maximal normalizer when its conjugacy class
has size 288 in a simple group of order 4032. -/
theorem order4032_isCoatom_sylow_seven_normalizer {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 4032) (hs : Nat.card (Sylow 7 G) = 288) (P : Sylow 7 G)
    (hC : centralizer (P : Set G) = P.toSubgroup) : IsCoatom (normalizer (P : Set G)) := by
  classical
  let N := normalizer (P : Set G)
  have hNi : N.index = 288 := P.card_eq_index_normalizer.symm.trans hs
  have hN : Nat.card N = 14 := by
    have h := N.card_mul_index
    rw [hNi, hG] at h
    omega
  change IsCoatom N
  refine ⟨?_, ?_⟩
  · intro ht
    rw [ht, Subgroup.index_top] at hNi
    omega
  · intro H hNH
    by_contra hproper
    have hi := seven_normalizer_index_ge_nine hG hs H hproper
    have hH := H.card_mul_index
    rw [hG] at hH
    have hsmall : Nat.card H ≤ 448 := by
      have hm := Nat.mul_le_mul_left (Nat.card H) hi
      rw [hH] at hm
      omega
    have hgt := Subgroup.card_lt_of_lt hNH
    rw [hN] at hgt
    have hPH : P.toSubgroup ≤ H := P.le_normalizer.trans hNH.le
    let R := P.subtype hPH
    let M := normalizer (R : Set H)
    have hM : M = N.subgroupOf H := (subgroupOf_normalizer_eq hPH).symm
    have hMc : Nat.card M = 14 := by
      rw [hM]
      exact (Nat.card_congr (subgroupOfEquivOfLe hNH.le).toEquiv).trans hN
    have hprod := M.card_mul_index
    rw [← R.card_eq_index_normalizer, hMc] at hprod
    have hd : Nat.card (Sylow 7 H) ∣ 288 := by
      apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 14)).mp
      rw [hprod]
      exact (show Nat.card H ∣ 4032 from hG ▸ H.card_subgroup_dvd_card)
    have hcases : ∀ d ∈ (288 : ℕ).divisors, 1 < d → d ≤ 32 → d ≡ 1 [MOD 7] → d = 8 := by
      decide +kernel
    have h8 := hcases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (by omega) (by omega)
      (card_sylow_modEq_one 7 H)
    have hlocal : centralizer (R : Set H) ≤ R.toSubgroup := by
      intro x hx
      change (x : G) ∈ P.toSubgroup
      apply hC.le
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      let z : H := ⟨y, hPH hy⟩
      have hz : z ∈ (R : Set H) := hy
      exact congrArg (fun t : H => (t : G)) (Subgroup.mem_centralizer_iff.mp hx z hz)
    exact order112_no_self_centralizing_seven (by omega) R hlocal h8

end Erdos1160

/-- info: 'Erdos1160.order4032_isCoatom_sylow_seven_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order4032_isCoatom_sylow_seven_normalizer

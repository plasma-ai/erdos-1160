module

public import Erdos1160.Order13200FiveLines
public import Erdos1160.Order13200ProperCount
import all Erdos1160.SeedFourteenSmallSylowActionCaps

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem false_of_order13200_simple (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 13200)
    (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨h5,hti⟩ := order13200_five_lines G hG hns
  have h3 := (order13200_sylow_three_eleven_counts G hG hns).1
  let H (P : Sylow 5 G) := normalizer (P : Set G)
  have hH (P : Sylow 5 G) : Nat.card (H P) = 75 := by
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer,h5,hG] at h
    change Nat.card (normalizer (P : Set G)) = 75
    omega
  have hT (T : Sylow 3 G) : Nat.card T = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 4400) hG (by decide)).1
  let lift (P : Sylow 5 G) (T : Sylow 3 (H P)) : Sylow 3 G :=
    Sylow.ofCard (T.toSubgroup.map (H P).subtype) (by
      rw [card_map_of_injective (H P).subtype_injective,hG,show (13200 : ℕ).factorization 3 = 1 by decide +kernel]
      exact (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 25) (hH P) (by decide)).1)
  have hle (P : Sylow 5 G) (T : Sylow 3 (H P)) : (lift P T).toSubgroup ≤ H P := map_subtype_le _
  have hinj (P : Sylow 5 G) : Function.Injective (lift P) := by
    intro T U hh
    apply Sylow.ext
    have he : T.toSubgroup.map (H P).subtype = U.toSubgroup.map (H P).subtype :=
      congrArg Sylow.toSubgroup hh
    exact (map_injective (H P).subtype_injective) he
  have h25 (P : Sylow 5 G) : Nat.card (Sylow 3 (H P)) = 25 := by
    let T : Sylow 3 (H P) := default
    have hh := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 25) (hH P) (by decide)).2
    have hd := T.card_dvd_index
    rw [hh] at hd
    have ht := (by decide : ∀ r ∈ (25 : ℕ).divisors, r ≡ 1 [MOD 3] → r = 1 ∨ r = 25) _
      (Nat.mem_divisors.mpr ⟨hd,by decide⟩) (card_sylow_modEq_one 3 (H P))
    apply ht.resolve_left
    intro h1
    let : Subsingleton (Sylow 3 (H P)) := Finite.card_le_one_iff_subsingleton.mp h1.le
    let : T.toSubgroup.Normal := T.normal_of_subsingleton
    let L := lift P T
    have hn : H P ≤ normalizer (L : Set G) := by
      apply (normal_subgroupOf_iff_le_normalizer (hle P T)).mp
      change ((T.toSubgroup.map (H P).subtype).comap (H P).subtype).Normal
      rw [comap_map_eq_self_of_injective (H P).subtype_injective]
      infer_instance
    have hncard := (normalizer (L : Set G)).card_mul_index
    rw [← L.card_eq_index_normalizer,h3,hG] at hncard
    have hv := card_dvd_of_le hn
    rw [hH,show Nat.card (normalizer (L : Set G)) = 132 by omega] at hv
    exact (by decide : ¬75 ∣ 132) hv
  have hmem (P : Sylow 5 G) (x : G) (hx : x ∈ H P) (ho : orderOf x = 5) : x ∈ P := by
    let y : H P := ⟨x,hx⟩
    let D := zpowers y
    have hc : Nat.card D = 5 := (Nat.card_zpowers _).trans ((orderOf_coe y).symm.trans ho)
    have hp : IsPGroup 5 D := IsPGroup.of_card (n := 1) (by rwa [pow_one])
    obtain ⟨R, hR⟩ := hp.exists_le_sylow
    let U := P.subtype P.le_normalizer
    let : Unique (Sylow 5 (H P)) := U.unique_of_normal normal_in_normalizer
    have hy := hR (mem_zpowers y)
    rw [Subsingleton.elim R U] at hy
    exact hy
  have hover (P Q : Sylow 5 G) (hne : P ≠ Q) : Nat.card ↥(H P ⊓ H Q) ≤ 3 := by
    let D := H P ⊓ H Q
    have hd := card_dvd_of_le (show D ≤ H P from inf_le_left)
    rw [hH] at hd
    have hnot : ¬5 ∣ Nat.card D := by
      intro hv
      obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := D) 5 hv
      have ho := (orderOf_coe x).trans hx
      have h : (x : G) ∈ P.toSubgroup ⊓ Q.toSubgroup := ⟨hmem P _ x.property.1 ho,hmem Q _ x.property.2 ho⟩
      rw [hti P Q hne,mem_bot] at h
      rw [h,orderOf_one] at ho
      contradiction
    exact (by decide : ∀ d ∈ (75 : ℕ).divisors, ¬5 ∣ d → d ≤ 3) _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hnot
  let e (P : Sylow 5 G) : Fin 25 ≃ Sylow 3 (H P) := (Finite.equivFinOfCardEq (h25 P)).symm
  let X := Sylow 5 G × Fin 12 × Fin 13
  let f (a : X) : Sylow 3 G × Sylow 3 G :=
    (lift a.1 (e a.1 ⟨a.2.1.val,by omega⟩), lift a.1 (e a.1 ⟨12 + a.2.2.val,by omega⟩))
  have hf : Function.Injective f := by
    rintro ⟨P,i,j⟩ ⟨Q,k,l⟩ he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change lift P (e P ⟨i.val,_⟩) = lift Q (e Q ⟨k.val,_⟩) at h1
    change lift P (e P ⟨12+j.val,_⟩) = lift Q (e Q ⟨12+l.val,_⟩) at h2
    have hPQ : P = Q := by
      by_contra hn
      let D := H P ⊓ H Q
      have ha := hover P Q hn
      have heq (R : Sylow 3 G) (hR : R.toSubgroup ≤ D) : R.toSubgroup = D :=
        eq_of_le_of_card_ge hR (by rw [hT];exact ha)
      have h₁ := heq _ (le_inf (hle P (e P ⟨i.val,by omega⟩)) (h1 ▸ hle Q _))
      have h₂ := heq _ (le_inf (hle P (e P ⟨12+j.val,by omega⟩)) (h2 ▸ hle Q _))
      have h := (e P).injective (hinj P (Sylow.ext (h₁.trans h₂.symm)))
      have hv := congrArg Fin.val h
      change i.val = 12 + j.val at hv
      omega
    subst Q
    have hi := congrArg Fin.val ((e P).injective (hinj P h1))
    have hj := congrArg Fin.val ((e P).injective (hinj P h2))
    change 12 + j.val = 12 + l.val at hj
    have ik : i = k := Fin.ext hi
    have jl : j = l := Fin.ext (by omega)
    simp [ik,jl]
  have hh := Nat.card_le_card_of_injective f hf
  change Nat.card (Sylow 5 G × Fin 12 × Fin 13) ≤ Nat.card (Sylow 3 G × Sylow 3 G) at hh
  simp only [Nat.card_prod,Nat.card_fin,h3,h5] at hh
  omega

theorem nonsolvable_order13200_le : gWith (fun G => ¬ Group.IsSolvable G) 13200 ≤ 669791922064496 := by
  have hz : gWith (fun G => IsSimpleGroup G) 13200 = 0 := by
    have he : {G : FiniteGrp.{0} | Nat.card G = 13200 ∧ IsSimpleGroup G} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro G ⟨hG,hi⟩
      let : IsSimpleGroup G := hi
      exact false_of_order13200_simple G hG (nonsolvable_of_simple_composite_even G (hG ▸ (by decide)) (hG ▸ (by decide)))
    simp [gWith,he]
  simpa only [hz,zero_add] using nonsolvable_catalogue_13200

end Erdos1160.SeedFourteen

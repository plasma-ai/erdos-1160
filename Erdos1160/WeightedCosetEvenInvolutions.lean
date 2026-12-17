module

public import Erdos1160.WeightedCosetInvolutionBound
import all Erdos1160.WeightedCosetInvolutionBound
import all Erdos1160.Order2520MoverGeneration
import all Erdos1160.Order1260SimpleDivisors

/-! # Even involutions as generators outside a marked maximal subgroup -/

@[expose] public section

open Subgroup Equiv MulAction Finset
open scoped Nat

namespace Erdos1160.WeightedCosets

abbrev EvenInvolutions (d : ℕ) := {t : Perm (Fin d) // t^2=1 ∧ Perm.sign t=1}

theorem card_even_involutions45_le : Nat.card (EvenInvolutions 45) ≤ 626788575285503108897974951936 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ix (k : Fin 12) : Fin (45/2+1) := ⟨2*k.val,by omega⟩
  let C (k : Fin 12) := CycleType 45 (ix k)
  let enc (t : EvenInvolutions 45) : (k : Fin 12) × C k := by
    have he := Perm.cycleType_of_pow_prime_eq_one t.property.1
    have hc : t.val.cycleType.sum = t.val.cycleType.card*2 := by
      calc
        _ = (Multiset.replicate t.val.cycleType.card 2).sum := congrArg Multiset.sum he
        _ = _ := by simp
    have hsize := t.val.sum_cycleType_le
    rw [hc,Fintype.card_fin] at hsize
    have hsign := t.property.2
    rw [Perm.sign_of_cycleType,hc] at hsign
    have hj : t.val.cycleType.card = 2*(t.val.cycleType.card/2) := by
      obtain ⟨a,ha⟩ := (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp hsign
      omega
    let k : Fin 12 := ⟨t.val.cycleType.card/2,by omega⟩
    refine ⟨k,t.val,?_⟩
    change t.val.cycleType = Multiset.replicate (2*(t.val.cycleType.card/2)) 2
    exact he.trans (congrArg (fun j => Multiset.replicate j 2) hj)
  have hinj : Function.Injective enc := fun _ _ hh => Subtype.ext
    (congrArg (fun e : (k : Fin 12) × C k => e.2.val) hh)
  calc
    _ ≤ Nat.card ((k : Fin 12) × C k) := Nat.card_le_card_of_injective enc hinj
    _ = ∑ k : Fin 12, Nat.card (C k) := Nat.card_sigma
    _ = ∑ k : Fin 12, 45! / ((45 - (2*k.val)*2)! * 2^(2*k.val) * (2*k.val)!) :=
      Finset.sum_congr rfl (fun k _ => card_transposition_cycle_type 45 (ix k))
    _ = _ := by decide +kernel

theorem even_count (P : FiniteGrp.{0} → Prop) {h n d B b : ℕ}
    (I : FiniteGrp.{0} → Type) [∀ A, Finite (I A)] (J : (A : FiniteGrp.{0}) → I A → Subgroup (Perm (Fin d)))
    (hc : ∀ A : FiniteGrp.{0}, Nat.card A = h → Nat.card (I A) ≤ B)
    (ht : Nat.card (EvenInvolutions d) ≤ b) (heven : 2 ∣ n) (hn : 2 < n)
    (cover : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G → IsSimpleGroup G ∧
      ∃ H : Subgroup G, Nat.card H = h ∧ IsCoatom H ∧
        ∀ A : FiniteGrp.{0}, (A ≃* H) → ∃ (i : I A) (F : G →* Perm (Fin d)),
          Function.Injective F ∧ H.map F = J A i) :
    gWith P n ≤ g h * B * b := by
  classical
  let C := cls '' {A : FiniteGrp.{0} | Nat.card A = h}
  let : Finite C := (classes_finite h).to_subtype
  let := Fintype.ofFinite C
  have hrep (c : C) : ∃ A : FiniteGrp.{0}, Nat.card A = h ∧ cls A = c.val := c.property
  choose A hA hAc using hrep
  let T := ((c : C) × I (A c)) × EvenInvolutions d
  let model (t : T) := cls (FiniteGrp.of ↥(J (A t.1.1) t.1.2 ⊔ zpowers t.2.val))
  have hsub : classesWith P n ⊆ Set.range model := by
    rintro _ ⟨G,⟨hG,hP⟩,rfl⟩
    obtain ⟨hs,H,hH,hm,rep⟩ := cover G hG hP
    let : IsSimpleGroup G := hs
    let H' := FiniteGrp.of H
    let c : C := ⟨cls H',H',hH,rfl⟩
    obtain ⟨m⟩ := (cls_eq_iff (A c) H').mp (hAc c)
    obtain ⟨i,F,hF,hJ⟩ := rep (A c) m
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ heven)
    obtain ⟨u,hu,hout⟩ := Order2520.exists_involution_outside H hm.1 v hv
    have hgen : H ⊔ zpowers u = ⊤ := hm.2 _ (lt_of_le_of_ne le_sup_left fun he => hout (by
      rw [he]; exact (show zpowers u ≤ H ⊔ zpowers u from le_sup_right) (mem_zpowers u)))
    let t : EvenInvolutions d := ⟨F u,by rw [← map_pow,← hu,pow_orderOf_eq_one,map_one],
      sign_eq_one_of_simple_of_two_lt_card (hG ▸ hn) F u⟩
    have hr : F.range = J (A c) i ⊔ zpowers t.val := by
      rw [← Subgroup.map_top,← hgen,Subgroup.map_sup,hJ,MonoidHom.map_zpowers]
    exact ⟨⟨⟨c,i⟩,t⟩,((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hF).trans (MulEquiv.subgroupCongr hr)⟩).symm⟩
  have hcard : Nat.card ((c : C) × I (A c)) ≤ g h * B := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _c : C, B := Finset.sum_le_sum fun c _ => hc _ (hA c)
      _ = Nat.card C * B := by simp [Nat.card_eq_fintype_card]
      _ = _ := by rw [Nat.card_coe_set_eq]; rfl
  exact (Set.ncard_le_ncard hsub (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans
      (show Nat.card T ≤ _ by rw [Nat.card_prod]; exact Nat.mul_le_mul hcard ht))

end Erdos1160.WeightedCosets

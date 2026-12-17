module

public import Erdos1160.Order13440SmallIndexObstructions
public import Erdos1160.SeedFourteenLinkedOrderScreens
public import Erdos1160.TwicePrimeModels
import Erdos1160.OrderTwoHundredTen
import Erdos1160.SylowMarkedTwoGenerators
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order1980Simple
import all Erdos1160.Order4032SevenNormalizerMaximal

/-! # A maximal dihedral subgroup at simple order 13440 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order13440

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem index_ne_eight {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 13440) (H : Subgroup G) (hH : H ≠ ⊤) (hi : H.index = 8) : False := by
  obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index H hH hi
  let v := f.codRestrict (alternatingGroup (Fin 8)) (fun x =>
    Perm.mem_alternatingGroup.mpr (sign_eq_one_of_simple_of_two_lt_card (by rw [hg]; decide) f x))
  have hv : Function.Injective v := fun x y he => hf (congrArg Subtype.val he)
  have hd := Subgroup.card_dvd_of_injective v hv
  rw [hg, nat_card_alternatingGroup, Nat.card_fin] at hd
  exact (by decide : ¬13440 ∣ (8 : ℕ).factorial / 2) hd

/-- The order-fourteen Sylow normalizer has no proper strict overgroup. -/
private theorem isCoatom_seven_normalizer {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 13440) (h₅ : Nat.card (Sylow 5 G) = 336) (P : Sylow 7 G)
    (hs : Nat.card (Sylow 7 G) = 960) (hC : centralizer (P : Set G) ≤ P.toSubgroup) :
    IsCoatom (normalizer (P : Set G)) := by
  let N := normalizer (P : Set G)
  have hNi : N.index = 960 := P.card_eq_index_normalizer.symm.trans hs
  have hN : Nat.card N = 14 := by
    have h := N.card_mul_index
    rw [hNi,hg] at h
    omega
  change IsCoatom N
  refine ⟨?_, ?_⟩
  · intro h
    simp [h] at hNi
  · intro H hNH
    by_contra hproper
    have hPH : P.toSubgroup ≤ H := P.le_normalizer.trans hNH.le
    let R := P.subtype hPH
    have hM : normalizer (R : Set H) = N.subgroupOf H := (subgroupOf_normalizer_eq hPH).symm
    have hMc : Nat.card (normalizer (R : Set H)) = 14 := by
      rw [hM,Nat.card_congr (subgroupOfEquivOfLe hNH.le).toEquiv,hN]
    have hprod := (normalizer (R : Set H)).card_mul_index
    rw [← R.card_eq_index_normalizer,hMc] at hprod
    have hi := H.card_mul_index
    rw [hg,← hprod,Nat.mul_assoc] at hi
    have hd : Nat.card (Sylow 7 H) * H.index = 960 := by omega
    have hdiv : Nat.card (Sylow 7 H) ∣ 960 := ⟨_,hd.symm⟩
    have hgt := card_lt_of_lt hNH
    rw [hN,← hprod] at hgt
    have hproper' := one_lt_index_of_ne_top hproper
    have hc : ∀ d ∈ (960 : ℕ).divisors, 1 < d → d ≡ 1 [MOD 7] →
        d = 8 ∨ d = 15 ∨ d = 64 ∨ d = 120 ∨ d = 960 := by decide +kernel
    rcases hc _ (Nat.mem_divisors.mpr ⟨hdiv,by decide⟩) (by omega)
      (card_sylow_modEq_one 7 H) with h | h | h | h | h
    · have hlocal : centralizer (R : Set H) ≤ R.toSubgroup := by
        intro x hx
        change (x : G) ∈ P.toSubgroup
        apply hC
        apply mem_centralizer_iff.mpr
        intro y hy
        let z : H := ⟨y,hPH hy⟩
        have hz : z ∈ (R : Set H) := hy
        exact congrArg (fun t : H => (t : G)) (mem_centralizer_iff.mp hx z hz)
      exact order112_no_self_centralizing_seven (by omega) R hlocal h
    · have h210 : Nat.card H = 210 := by omega
      obtain ⟨D,hDn,hD⟩ := exists_normal_seven_of_card_two_hundred_ten h210
      let Q : Sylow 7 H := Sylow.ofCard D (by rw [hD,h210]; decide +kernel)
      let _ := Sylow.unique_of_normal Q hDn
      have hh := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 7 H))
      omega
    · rw [h] at hd
      exact index_ne_fifteen hg h₅ H (by omega)
    · rw [h] at hd
      exact index_ne_eight hg H hproper (by omega)
    · rw [h] at hd
      omega

/-- The linked Sylow counts and a small coset action give a maximal dihedral subgroup. -/
theorem seven_dihedral_maximal (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 13440)
    (hns : ¬ Group.IsSolvable G)
    (hsmall : ∃ H : Subgroup G, H.index = 15 ∨ H.index = 16 ∨ H.index = 21 ∨ H.index = 35) :
    ∃ H : Subgroup G, IsCoatom H ∧ Nonempty (DihedralGroup 7 ≃* H) := by
  obtain ⟨_,h₅,h₇⟩ := SeedFourteen.order13440_sylow_three_five_seven_counts G hg hns
  have hs := h₇.resolve_left (seven_count_ne_one_twenty hg h₅ hsmall)
  let P : Sylow 7 G := default
  obtain ⟨hP,hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1920) hg (by decide)
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  have hN : Nat.card N = 14 := by
    have h := N.card_mul_index
    rw [← P.card_eq_index_normalizer,hs,hg] at h
    omega
  have hnc := noncentral_sylow_normalizer_of_simple P (by omega) (by omega)
  let : IsCyclic P := isCyclic_of_prime_card (show Nat.card P = 7 from hP)
  have hPC : P.toSubgroup ≤ C := le_centralizer _
  have hCN : C < N := lt_of_le_not_ge (centralizer_le_normalizer _) hnc
  have hd := card_dvd_of_le hCN.le
  have hp := card_dvd_of_le hPC
  have hlt := card_lt_of_lt hCN
  rw [hN] at hd hlt
  rw [show Nat.card P = 7 from hP] at hp
  have hC : C ≤ P.toSubgroup := (eq_of_le_of_card_ge hPC (by omega)).ge
  refine ⟨N,isCoatom_seven_normalizer hg h₅ P hs hC,?_⟩
  rcases order_twice_prime_models Nat.prime_seven (by decide) N hN with hf | hf
  · exfalso
    apply hnc
    intro g hg'
    apply mem_centralizer_iff.mpr
    intro a ha
    let x : N := ⟨a,P.le_normalizer ha⟩
    let y : N := ⟨g,hg'⟩
    let f := Classical.choice hf
    have h : x * y = y * x := f.injective (by simp only [map_mul]; exact mul_comm _ _)
    exact congrArg Subtype.val h
  · exact ⟨(Classical.choice hf).symm⟩

end Erdos1160.Order13440

/-- info: 'Erdos1160.Order13440.seven_dihedral_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order13440.seven_dihedral_maximal

module

public import Erdos1160.Order1344Sylow
import all Erdos1160.OrderOneHundredSixtyEightNormalizer
import Erdos1160.OrderThreeHundredThirtySixSylow
import Erdos1160.FourSylowThree

/-!
# The eight-point Sylow seven action at order 1344

The degree-eight normalizer constrains the order of the image.
The action kernel has order 4, 8, 12, or 24.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

local instance order1344KernelPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem order1344_card_normalizer_divides {C : Subgroup (Perm (Fin 8))}
    (hC : Nat.card C = 7) : Nat.card (normalizer (C : Set (Perm (Fin 8)))) ∣ 42 := by
  let : IsCyclic C := isCyclic_of_prime_card hC
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 7 (hC.symm ▸ dvd_rfl)
  have hx' : orderOf (x : Perm (Fin 8)) = 7 := (Subgroup.orderOf_coe x).trans hx
  have hz : zpowers (x : Perm (Fin 8)) = C := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr x.property)
    rw [Nat.card_zpowers, hx', hC]
  have hc : Nat.card (centralizer (C : Set (Perm (Fin 8)))) = 7 := by
    rw [← hz, zpowers_eq_closure, centralizer_closure]
    exact card_centralizer_order_seven_perm_eight (x : Perm (Fin 8)) hx'
  let f := C.normalizerMonoidHom
  have hk : Nat.card f.ker = 7 := by
    change Nat.card C.normalizerMonoidHom.ker = 7
    rw [normalizerMonoidHom_ker, Nat.card_congr
      (subgroupOfEquivOfLe (centralizer_le_normalizer (C : Set (Perm (Fin 8))))).toEquiv, hc]
  have hAut : Nat.card (MulAut C) = 6 := by rw [IsCyclic.card_mulAut, hC]; decide
  have hrange : Nat.card f.range ∣ 6 := hAut ▸ f.range.card_subgroup_dvd_card
  rw [← Subgroup.card_ker_mul_card_range f, hk]
  exact Nat.mul_dvd_mul_left 7 hrange

/-- For a degree-eight permutation group of order at least fifty-six here,
the Sylow seven subgroup cannot be normal. Its normalizer would be too small. -/
theorem card_sylow_seven_eq_eight_of_degree_eight {Q : Type} [Group Q] [Finite Q]
    {m : ℕ} (hQ : Nat.card Q = 7 * m) (hm : m ∣ 48) (hlo : 8 ≤ m)
    (f : Q →* Perm (Fin 8)) (hf : Function.Injective f) : Nat.card (Sylow 7 Q) = 8 := by
  let P : Sylow 7 Q := default
  have hn : ¬ 7 ∣ m := fun h => (by decide : ¬ 7 ∣ 48) (h.trans hm)
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul (a := 1) P hQ hn
  rcases card_sylow_seven_eq_one_or_eight_of_index_dvd_forty_eight P (hi ▸ hm) with hs | hs
  · let : Subsingleton (Sylow 7 Q) := Finite.card_le_one_iff_subsingleton.mp hs.le
    let : (P : Subgroup Q).Normal := P.normal_of_subsingleton
    have hp : Nat.card ((P : Subgroup Q).map f) = 7 := (card_map_of_injective hf).trans hP
    have hle : f.range ≤ normalizer (((P : Subgroup Q).map f) : Set (Perm (Fin 8))) := by
      simpa only [(P : Subgroup Q).normalizer_eq_top, Subgroup.map_top] using
        (le_normalizer_map (H := (P : Subgroup Q)) f)
    have hc := (card_le_of_le hle).trans (card_normalizer_order_seven_perm_eight_le _ hp)
    rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, hQ] at hc
    omega
  · exact hs

/-- The four possible kernels of the eight-point Sylow-seven action. -/
theorem order1344_eight_sylow_kernel_cases {G : FiniteGrp.{0}} (hG : Nat.card G = 1344)
    (hc : Nat.card (Sylow 7 G) = 8) :
    HasOrder1344EightSylowQuotient 336 4 G ∨ HasOrder1344EightSylowQuotient 168 8 G ∨
    HasOrder1344EightSylowQuotient 112 12 G ∨ HasOrder1344EightSylowQuotient 56 24 G := by
  classical
  let P : Sylow 7 G := default
  let u := MulAction.toPermHom G (Sylow 7 G)
  let e : Sylow 7 G ≃ Fin 8 := (Finite.equivFin (Sylow 7 G)).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hfker : f.ker = u.ker := by
    ext x
    change e.permCongrHom (u x) = 1 ↔ u x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  let H := normalizer (P : Set G)
  have hle : f.ker ≤ H := by
    rw [hfker]
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 7 G) => v P) (MonoidHom.mem_ker.mp hx)
  have hHc : Nat.card H = 168 := by
    have hh := H.card_mul_index
    rw [show H.index = 8 from P.card_eq_index_normalizer.symm.trans hc, hG] at hh
    omega
  have hnot : ¬ 7 ∣ Nat.card f.ker := by
    rw [hfker]
    exact not_dvd_card_sylow_action_ker_of_card_eq_prime
      (fun Q => (order1344_sylow_seven_order_index hG Q).1) (by rw [hc]; decide)
  have hP := (order1344_sylow_seven_order_index hG P).1
  let A := (P : Subgroup G).map f
  have hA : Nat.card A = 7 := by
    have hDisj : Disjoint f.ker (P : Subgroup G) :=
      disjoint_of_coprime_natCard (by rw [hP]; exact (Nat.prime_seven.coprime_iff_not_dvd.mpr hnot).symm)
    let fP := f.domRestrict (P : Subgroup G)
    have hi : Function.Injective fP := by
      rw [← MonoidHom.ker_eq_bot_iff]
      change (f.domRestrict (P : Subgroup G)).ker = ⊥
      rw [MonoidHom.ker_domRestrict, subgroupOf_eq_bot]
      exact hDisj
    have hr : fP.range = A := by
      change (f.comp (P : Subgroup G).subtype).range = A
      rw [MonoidHom.range_comp, range_subtype]
    exact hr ▸ (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).symm.trans hP
  let S := H.map f
  have hSA : A ≤ S := map_mono le_normalizer
  have hSn : S ≤ normalizer (A : Set (Perm (Fin 8))) := le_normalizer_map f
  have hSd : Nat.card S ∣ 42 := (card_dvd_of_le hSn).trans (order1344_card_normalizer_divides hA)
  have hS7 : 7 ∣ Nat.card S := hA ▸ card_dvd_of_le hSA
  have hprodS : Nat.card f.ker * Nat.card S = 168 := by
    have hh := card_ker_mul_card_range (f.comp H.subtype)
    rw [MonoidHom.range_comp, range_subtype] at hh
    change Nat.card (f.ker.subgroupOf H) * Nat.card S = Nat.card H at hh
    rwa [Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv, hHc] at hh
  have ht : ∀ s : Fin 43, (s.val ∣ 42) → (7 ∣ s.val) →
      s.val = 7 ∨ s.val = 14 ∨ s.val = 21 ∨ s.val = 42 := by decide +kernel
  have hs : Nat.card S = 7 ∨ Nat.card S = 14 ∨ Nat.card S = 21 ∨ Nat.card S = 42 :=
    ht ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hSd)⟩ hSd hS7
  let Q := FiniteGrp.of f.range
  have hprodQ : Nat.card f.ker * Nat.card Q = 1344 := (card_ker_mul_card_range f).trans hG
  have he := extensionOfKernelOrder_of_quotient (E := G) f.ker
    (QuotientGroup.quotientKerEquivRange f)
  have hcQ {m : ℕ} (hQc : Nat.card Q = 7 * m) (hm : m ∣ 48) (hlo : 8 ≤ m) :
      Nat.card (Sylow 7 Q) = 8 :=
    card_sylow_seven_eq_eight_of_degree_eight hQc hm hlo f.range.subtype f.range.subtype_injective
  rcases hs with h | h | h | h <;> rw [h] at hprodS
  · have hk : Nat.card f.ker = 24 := by omega
    rw [hk] at he hprodQ
    exact Or.inr (Or.inr (Or.inr ⟨Q, by omega, hcQ (m := 8) (by omega) (by decide) (by decide), he⟩))
  · have hk : Nat.card f.ker = 12 := by omega
    rw [hk] at he hprodQ
    exact Or.inr (Or.inr (Or.inl ⟨Q, by omega, hcQ (m := 16) (by omega) (by decide) (by decide), he⟩))
  · have hk : Nat.card f.ker = 8 := by omega
    rw [hk] at he hprodQ
    exact Or.inr (Or.inl ⟨Q, by omega, hcQ (m := 24) (by omega) (by decide) (by decide), he⟩)
  · have hk : Nat.card f.ker = 4 := by omega
    rw [hk] at he hprodQ
    exact Or.inl ⟨Q, by omega, hcQ (m := 48) (by omega) (by decide) (by decide), he⟩

end Erdos1160

module

public import Erdos1160.Order1344Sylow
public import Erdos1160.OrderThreeHundredThirtySixSylow
import all Erdos1160.OrderThreeHundredThirtySixSylow

/-!
# Faithful degree-eight images at order 1344

A subgroup containing the order-twenty-one Sylow seven normalizer
has order 21, 168, or 1344. At most two elements beyond the normalizer
generate the whole image. The marked degree-eight action fixes the
isomorphism model of the normalizer, so two permutations suffice for the count.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

local instance order1344EightPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The only orders of subgroups containing a Sylow seven normalizer when
there are sixty-four Sylow seven subgroups. -/
theorem order1344_orders_over_normalizer {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 1344) (P : Sylow 7 G) (hn : Nat.card (Sylow 7 G) = 64)
    {K : Subgroup G} (hHK : normalizer (P : Set G) ≤ K) :
    Nat.card K = 21 ∨ Nat.card K = 168 ∨ Nat.card K = 1344 := by
  let H := normalizer (P : Set G)
  have hH : Nat.card H = 21 := order1344_sylow_seven_normalizer_card hG P hn
  have hPK : (P : Subgroup G) ≤ K := le_normalizer.trans hHK
  let Q := P.subtype hPK
  have hQN : Nat.card (normalizer (Q : Set K)) = 21 := by
    change Nat.card (normalizer (((P : Subgroup G).subgroupOf K) : Set K)) = 21
    rw [← subgroupOf_normalizer_eq hPK]
    exact (Nat.card_congr (subgroupOfEquivOfLe hHK).toEquiv).trans hH
  have hprod : 21 * Nat.card (Sylow 7 K) = Nat.card K := by
    have hh := (normalizer (Q : Set K)).card_mul_index
    rwa [hQN, ← Q.card_eq_index_normalizer] at hh
  have hdiv : Nat.card (Sylow 7 K) ∣ 64 := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 21)).mp
    rw [hprod]
    have hdG : Nat.card K ∣ 1344 := hG ▸ K.card_subgroup_dvd_card
    exact hdG
  have htest : ∀ i : Fin 65, i.val ∣ 64 → i.val ≡ 1 [MOD 7] →
      i.val = 1 ∨ i.val = 8 ∨ i.val = 64 := by decide +kernel
  have hc : Nat.card (Sylow 7 K) = 1 ∨ Nat.card (Sylow 7 K) = 8 ∨ Nat.card (Sylow 7 K) = 64 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdiv)⟩ hdiv
      (card_sylow_modEq_one 7 K)
  rcases hc with h | h | h <;> rw [h] at hprod <;> omega

/-- The normalizer and an element outside it generate the group if no
order-168 subgroup contains the normalizer. -/
theorem order1344_generated_by_normalizer_and_one {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 1344) (P : Sylow 7 G) (hn : Nat.card (Sylow 7 G) = 64)
    (hno : ¬ ∃ K : Subgroup G, normalizer (P : Set G) ≤ K ∧ Nat.card K = 168)
    (x : G) (hx : x ∉ normalizer (P : Set G)) :
    normalizer (P : Set G) ⊔ zpowers x = ⊤ := by
  let H := normalizer (P : Set G)
  let K := H ⊔ zpowers x
  have hHK : H ≤ K := le_sup_left
  have hHx : x ∈ K := (show zpowers x ≤ K from le_sup_right) (mem_zpowers x)
  rcases order1344_orders_over_normalizer hG P hn hHK with h | h | h
  · have hH := order1344_sylow_seven_normalizer_card hG P hn
    have hEq : H = K := eq_of_le_of_card_ge hHK (h.trans hH.symm).le
    have hxH : x ∈ H := hEq.symm ▸ hHx
    exact (hx hxH).elim
  · exact (hno ⟨K, hHK, h⟩).elim
  · exact K.eq_top_of_card_eq (h.trans hG.symm)

private theorem order1344_generated_by_normalizer_and_two {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 1344) (P : Sylow 7 G) (hn : Nat.card (Sylow 7 G) = 64)
    (L : Subgroup G) (hHL : normalizer (P : Set G) ≤ L) (hL : Nat.card L = 168) :
    ∃ x y : G, (normalizer (P : Set G) ⊔ zpowers x) ⊔ zpowers y = ⊤ := by
  let H := normalizer (P : Set G)
  have hH : Nat.card H = 21 := order1344_sylow_seven_normalizer_card hG P hn
  obtain ⟨x, hxL, hxH⟩ : ∃ x : G, x ∈ L ∧ x ∉ H := by
    by_contra! h
    have heq : H = L := le_antisymm hHL h
    rw [heq, hL] at hH
    contradiction
  let K := H ⊔ zpowers x
  have hHK : H ≤ K := le_sup_left
  have hKL : K ≤ L := sup_le hHL (zpowers_le.mpr hxL)
  have hxK : x ∈ K := (show zpowers x ≤ K from le_sup_right) (mem_zpowers x)
  have hK : Nat.card K = 168 := by
    rcases order1344_orders_over_normalizer hG P hn hHK with h | h | h
    · exact (hxH ((eq_of_le_of_card_ge hHK (h.trans hH.symm).le).symm ▸ hxK)).elim
    · exact h
    · have hc := card_le_of_le hKL
      rw [h, hL] at hc
      omega
  have hEq : K = L := eq_of_le_of_card_ge hKL (hL.trans hK.symm).le
  obtain ⟨y, hy⟩ : ∃ y : G, y ∉ L := by
    by_contra! h
    have heq := (eq_top_iff' L).mpr h
    rw [heq, card_top, hG] at hL
    contradiction
  let M := K ⊔ zpowers y
  have hKM : K ≤ M := le_sup_left
  have hyM : y ∈ M := (show zpowers y ≤ M from le_sup_right) (mem_zpowers y)
  have hM : Nat.card M = 1344 := by
    rcases order1344_orders_over_normalizer hG P hn (hHK.trans hKM) with h | h | h
    · have hc := card_le_of_le hKM
      rw [hK, h] at hc
      omega
    · have heq := eq_of_le_of_card_ge hKM (h.trans hK.symm).le
      exact (hy (hEq ▸ heq.symm ▸ hyM)).elim
    · exact h
  exact ⟨x, y, M.eq_top_of_card_eq (hM.trans hG.symm)⟩

/-- A degree-eight model generated by a marked order-twenty-one normalizer and
at most two additional permutations. -/
def HasOrder1344EightPointModel (G : FiniteGrp.{0}) : Prop :=
  ∃ H : Subgroup (Perm (Fin 8)), Nat.card H = 21 ∧ order336PrimeSubgroup ≤ H ∧
    H ≤ normalizer (order336PrimeSubgroup : Set (Perm (Fin 8))) ∧
    ∃ x y : Perm (Fin 8), Nonempty (G ≃* ↥((H ⊔ zpowers x) ⊔ zpowers y))

/-- A faithful action on eight letters gives the marked model by conjugating
the Sylow seven subgroup to the fixed seven-cycle subgroup. -/
theorem order1344_eight_point_model_of_injective {G : FiniteGrp.{0}}
    (hG : Nat.card G = 1344) (P : Sylow 7 G) (hn : Nat.card (Sylow 7 G) = 64)
    (L : Subgroup G) (hHL : normalizer (P : Set G) ≤ L) (hL : Nat.card L = 168)
    (u : G →* Perm (Fin 8)) (hu : Function.Injective u) : HasOrder1344EightPointModel G := by
  let C := (P : Subgroup G).map u
  have hC : Nat.card C = 7 := (card_map_of_injective hu).trans
    (order1344_sylow_seven_order_index hG P).1
  have hpow : (Nat.card (Perm (Fin 8))).factorization 7 = 1 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide +kernel
  let Cp : Sylow 7 (Perm (Fin 8)) := Sylow.ofCard C (by rw [hC, hpow, pow_one])
  let Rp : Sylow 7 (Perm (Fin 8)) :=
    Sylow.ofCard order336PrimeSubgroup (by rw [card_order336PrimeSubgroup, hpow, pow_one])
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (Perm (Fin 8)) Cp Rp
  let f := (MulAut.conj a).toMonoidHom.comp u
  have hf : Function.Injective f := (MulAut.conj a).injective.comp hu
  have hPf : (P : Subgroup G).map f = order336PrimeSubgroup := by
    rw [show f = (MulAut.conj a).toMonoidHom.comp u from rfl, ← map_map]
    exact congrArg Sylow.toSubgroup ha
  let H := normalizer (P : Set G)
  let T := H.map f
  have hTc : Nat.card T = 21 := (card_map_of_injective hf).trans
    (order1344_sylow_seven_normalizer_card hG P hn)
  obtain ⟨x, y, hgen⟩ := order1344_generated_by_normalizer_and_two hG P hn L hHL hL
  have hr : (T ⊔ zpowers (f x)) ⊔ zpowers (f y) = f.range := by
    rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers]
  exact ⟨T, hTc, hPf ▸ map_mono le_normalizer, hPf ▸ le_normalizer_map f, f x, f y,
    ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hr.symm)⟩⟩

/-- The two movers in the marked degree-eight model give at most 40320 squared classes. -/
theorem gWith_order1344_eight_point_model_le :
    gWith HasOrder1344EightPointModel 1344 ≤ 1625702400 := by
  classical
  let R := order336PrimeSubgroup
  let N := normalizer (R : Set (Perm (Fin 8)))
  by_cases hex : ∃ H : Subgroup (Perm (Fin 8)), Nat.card H = 21 ∧ R ≤ H ∧ H ≤ N
  · obtain ⟨H, hH, hrH, hHN⟩ := hex
    let code (xy : Perm (Fin 8) × Perm (Fin 8)) :=
      cls (FiniteGrp.of ↥((H ⊔ zpowers xy.1) ⊔ zpowers xy.2))
    have hcover : classesWith HasOrder1344EightPointModel 1344 ⊆ Set.range code := by
      rintro _ ⟨G, ⟨_, H', hH', hrH', hH'N, x, y, ⟨e⟩⟩, rfl⟩
      have he : H' = H := order336_stabilizer_eq_of_card_eq hrH' hrH hH'N hHN (hH'.trans hH.symm)
      subst H'
      exact ⟨(x, y), ((cls_eq_iff G _).mpr ⟨e⟩).symm⟩
    have hc := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := code))
    rw [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_perm, Nat.card_fin] at hc
    exact (Set.ncard_le_ncard hcover (Set.finite_range code)).trans (hc.trans (by decide))
  · have he : classesWith HasOrder1344EightPointModel 1344 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨G, ⟨_, H, hH, hrH, hHN, _⟩, _⟩
      exact hex ⟨H, hH, hrH, hHN⟩
    change (classesWith HasOrder1344EightPointModel 1344).ncard ≤ _
    rw [he, Set.ncard_empty]
    decide

end Erdos1160

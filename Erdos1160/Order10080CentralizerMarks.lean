module

public import Erdos1160.SylowCore
import Mathlib.GroupTheory.Transfer

/-! # Characteristic Sylow subgroups in a prime-order centralizer -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order10080

/-- A Sylow subgroup characteristic in the kernel of the normalizer action
gives a subgroup normalized by the whole normalizer. The central subgroup forces
the local Sylow normalizer to contain a subgroup of order p. -/
theorem exists_normalized_mark {G : Type} [Group G] [Finite G] (P : Subgroup G)
    {p : ℕ} [Fact p.Prime] (hP : Nat.card P = p) {q b a c : ℕ} [Fact q.Prime]
    (hC : Nat.card (centralizer (P : Set G)) = c) (hc : c = q ^ a * b) (hb : ¬q ∣ b)
    (ht : ∀ d ∈ c.divisors, p ∣ d → q ^ a ∣ d → c / d ≡ 1 [MOD q] → d = c) :
    ∃ W : Subgroup G, Nat.card W = q ^ a ∧ normalizer (P : Set G) ≤ normalizer (W : Set G) := by
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  let K := P.normalizerMonoidHom.ker
  have hK : K = C.subgroupOf N := P.normalizerMonoidHom_ker
  have hcard : Nat.card K = c := by
    rw [hK,Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (P : Set G))).toEquiv,hC]
  let P₀ := P.subgroupOf N
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hPK : P₀ ≤ K := by
    intro x hx
    rw [hK]
    exact P.le_centralizer hx
  let Z := P₀.subgroupOf K
  have hZ : Nat.card Z = p := (Nat.card_congr (subgroupOfEquivOfLe hPK).toEquiv).trans
    ((Nat.card_congr (subgroupOfEquivOfLe P.le_normalizer).toEquiv).trans hP)
  have hZc : Z ≤ center K := by
    intro x hx
    apply mem_center_iff.mpr
    intro y
    apply Subtype.ext
    apply Subtype.ext
    have hy : ((y : N) : G) ∈ C := (show (y : N) ∈ C.subgroupOf N from hK ▸ y.property)
    exact (mem_centralizer_iff.mp hy ((x : N) : G) hx).symm
  let Q : Sylow q K := default
  let M := normalizer (Q : Set K)
  have hQ := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := a) (k := b) (hcard.trans hc) hb).1
  have hZM : Z ≤ M := hZc.trans ((center_le_centralizer _).trans (centralizer_le_normalizer _))
  have hm := M.card_mul_index
  rw [← Q.card_eq_index_normalizer,hcard] at hm
  have hfull : Nat.card M = c := ht _ (Nat.mem_divisors.mpr
    ⟨hcard ▸ M.card_subgroup_dvd_card,hcard ▸ Nat.card_pos.ne'⟩)
    (hZ ▸ card_dvd_of_le hZM) (hQ ▸ card_dvd_of_le Q.le_normalizer)
    (by rw [← hm,Nat.mul_div_cancel_left _ Nat.card_pos]; exact card_sylow_modEq_one q K)
  let : Q.toSubgroup.Normal :=
    normalizer_eq_top_iff.mp (M.eq_top_of_card_eq (hfull.trans hcard.symm))
  let : Q.toSubgroup.Characteristic := Q.characteristic_of_normal inferInstance
  let V := Q.toSubgroup.map K.subtype
  let : V.Normal := inferInstanceAs ((Q.toSubgroup.map K.subtype).Normal)
  let W := V.map N.subtype
  refine ⟨W,(card_map_of_injective N.subtype_injective).trans
    ((card_map_of_injective K.subtype_injective).trans hQ),?_⟩
  apply (normal_subgroupOf_iff_le_normalizer (map_subtype_le V)).mp
  change ((V.map N.subtype).comap N.subtype).Normal
  rw [comap_map_eq_self_of_injective N.subtype_injective]
  infer_instance

/-- A subgroup of order q to a embeds as a normal subgroup in a subgroup of
order q to a plus one whenever that larger power divides the group order. -/
theorem next_prime_power_dvd_normalizer {G : Type} [Group G] [Finite G] (W : Subgroup G)
    {q a : ℕ} (hq : q.Prime) (hW : Nat.card W = q^a) (hd : q^(a+1) ∣ Nat.card G) :
    q^(a+1) ∣ Nat.card (normalizer (W : Set G)) := by
  obtain ⟨T,hT,hWT,_⟩ := Sylow.exists_subgroup_card_pow_prime_le_le hq (H := W) (L := ⊤)
    (n := a+1) (by rw [hW]; exact pow_dvd_pow _ (by omega))
    (by rwa [card_top]) le_top
  let U := W.subgroupOf T
  have hU : Nat.card U = q^a := (Nat.card_congr (subgroupOfEquivOfLe hWT).toEquiv).trans hW
  have hn : U.Normal := normal_of_index_eq_minFac_card (by
    rw [U.index_eq_card_div,hU,hT,Nat.pow_minFac (by omega),hq.minFac_eq,pow_succ,
      Nat.mul_div_cancel_left _ (pow_pos hq.pos _)])
  exact hT ▸ card_dvd_of_le ((normal_subgroupOf_iff_le_normalizer hWT).mp hn)

end Erdos1160.Order10080

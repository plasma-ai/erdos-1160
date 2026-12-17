module

public import Erdos1160.Order15840FiveFixed
import all Erdos1160.Order1040SylowFixedPoints
import Erdos1160.Order1680SimpleNormalizers

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order15840

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem five_mover_data (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G)
    (Q : Sylow 5 (normalizer (P : Set G))) {q : G} (hq : orderOf q = 5)
    (hqW : zpowers q = Q.toSubgroup.map (normalizer (P : Set G)).subtype) :
    Nat.card (fixedBy (Sylow 11 G) q) = 4 ∧
      ∃ u : G, orderOf u = 2 ∧ u ∈ normalizer (zpowers q : Set G) ∧
        ∀ R : Sylow 11 G, u • R ≠ R := by
  classical
  let N := normalizer (P : Set G)
  let K := normalizer (Q : Set N)
  let D := Q.toSubgroup.map N.subtype
  have hQ := local_five hG hns P Q
  have hD : Nat.card D = 5 := (card_map_of_injective N.subtype_injective).trans hQ.1
  let W := (Q.isPGroup'.map N.subtype).toSylow (show ¬ 5 ∣ D.index by rw [D.index_eq_card_div,hG,hD]; decide)
  have hqP : q ∈ N := (zpowers_le.mp (hqW ▸ (map_subtype_le _)))
  have hP := (eleven hG hns P).1
  let f := P.toSubgroup.normalizerMonoidHom.comp K.subtype
  have hker : f.ker.map K.subtype ≤ P.toSubgroup.normalizerMonoidHom.ker := by
    rintro _ ⟨v,hv,rfl⟩
    exact hv
  have hd := card_dvd_of_le hker
  rw [card_map_of_injective K.subtype_injective,normalizerMonoidHom_ker] at hd
  change Nat.card f.ker ∣ Nat.card ((centralizer (P : Set G)).subgroupOf N) at hd
  rw [Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (P : Set G))).toEquiv] at hd
  have hf : Function.Injective f := f.ker_eq_bot_iff.mp (card_eq_one.mp (Nat.eq_one_of_dvd_coprimes
    (by decide : Nat.Coprime 10 11) (f.ker.card_subgroup_dvd_card.trans (dvd_of_eq hQ.2.1)) (hd.trans (centralizer_eleven hG hns P))))
  let : IsCyclic P := isCyclic_of_prime_card hP
  let j := (IsCyclic.mulAutMulEquiv P).toMonoidHom.comp f
  have hj : Function.Injective j := (IsCyclic.mulAutMulEquiv P).injective.comp hf
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (by rw [show Nat.card K = 10 from hQ.2.1]; decide)
  let v : G := (t : N)
  have hv : orderOf v = 2 := (Subgroup.orderOf_coe (t : N)).trans ((Subgroup.orderOf_coe t).trans ht)
  have hvP : v ∈ N := (t : N).property
  have hvC : v ∉ centralizer (P : Set G) := fun h =>
    (by decide : ¬ 2 ∣ 11) ((hv ▸ (centralizer (P : Set G)).orderOf_dvd_natCard h).trans (centralizer_eleven hG hns P))
  have hvI := (involution_centralizes_or_inverts_prime_subgroup P.toSubgroup hP (hv ▸ pow_orderOf_eq_one v) hvP).resolve_left hvC
  have hvW : v ∈ centralizer (W : Set G) := by
    apply mem_centralizer_iff.mpr
    rintro _ ⟨a,ha,rfl⟩
    let b : K := ⟨a,Q.le_normalizer ha⟩
    have he : b*t=t*b := hj (by simp only [map_mul]; exact mul_comm _ _)
    exact congrArg (fun z : K => ((z : N) : G)) he
  have hc : Nat.card (Sylow 5 G) ≠ 176 := by
    intro he
    have hn : Nat.card (normalizer (W : Set G)) = 90 := (five hG hns W).2.2.trans (he ▸ rfl)
    obtain ⟨hm,hd',hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns W hD
    rw [hn] at hm
    have hs := (by decide : ∀ i ∈ (4 : ℕ).divisors, 1 < i → 2 ∣ i) _ (Nat.mem_divisors.mpr ⟨hd',by decide⟩) hlt
    have ht' : 2 ∣ Nat.card (centralizer (W : Set G)) := hv ▸ (centralizer (W : Set G)).orderOf_dvd_natCard hvW
    exact (by decide : ¬ 4 ∣ 90) (hm ▸ Nat.mul_dvd_mul ht' hs)
  have hcase := (five hG hns W).2.1
  have hh : Nat.card (Sylow 5 G) = 66 ∨ Nat.card (Sylow 5 G) = 396 := by rcases hcase with h|h|h <;> tauto
  refine ⟨fixed_four hG hns P W hq hqW hqP hh,?_⟩
  obtain ⟨u,hu,huW,huF⟩ := exists_free_involution hG hns P hv hvP hvI W hh
  exact ⟨u,hu,by rw [hqW]; exact huW,huF⟩

end Erdos1160.Order15840

module

public import Erdos1160.Order12600AlternatingInventory
import Erdos1160.OrderTwelveCharacteristic

/-! # Large subgroups of the order-300 point stabilizer -/

@[expose] public section

open Subgroup
namespace Erdos1160.Order12600

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem normalizer_two_not_ten (J K : Subgroup B) (hj : Nat.card J = 2) (hk : Nat.card K = 10)
    (h : K ≤ normalizer (J : Set B)) : False := by
  obtain ⟨P,hp⟩ := (IsPGroup.of_card (p := 2) (show Nat.card J = 2^1 from hj)).exists_le_sylow
  have hi : (J.subgroupOf P.toSubgroup).index = 2 := by
    rw [index_eq_card_div,Nat.card_congr (subgroupOfEquivOfLe hp).toEquiv,(sylow_two_data P).1,hj]
  have hpn := (normal_subgroupOf_iff_le_normalizer hp).mp (normal_of_index_eq_two hi)
  have h4 := card_dvd_of_le hpn
  have h10 := card_dvd_of_le h
  rw [(sylow_two_data P).1] at h4
  rw [hk] at h10
  have hb := proper_card_le _ (proper_normalizer (K := J) (by omega) (by omega))
  have hz := Nat.card_pos (α := normalizer (J : Set B))
  omega

theorem product_cases (L : Subgroup A) (hi : L.index ≤ 41) :
    ∃ K : Subgroup B, L = (⊤ : Subgroup C).prod K ∨ L = (⊥ : Subgroup C).prod K := by
  classical
  let f := (MonoidHom.snd C B).comp L.subtype
  let g := (MonoidHom.fst C B).comp L.subtype
  let K := f.range
  let c := g.comp f.ker.subtype
  have hc : Function.Injective c := by
    intro u v h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext h
    exact u.property.trans v.property.symm
  have hd := card_dvd_of_injective c hc
  rw [card_C] at hd
  have hparts := card_ker_mul_card_range f
  change Nat.card f.ker * Nat.card K = Nat.card L at hparts
  have htop : L ≤ (⊤ : Subgroup C).prod K := fun z hz => ⟨trivial,⟨⟨z,hz⟩,rfl⟩⟩
  refine ⟨K,?_⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with h1 | h5
  · have hf := f.ker_eq_bot_iff.mp (f.ker.eq_bot_of_card_eq h1)
    rw [h1,one_mul] at hparts
    have hdg := g.range.card_subgroup_dvd_card
    rw [card_C] at hdg
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdg with hg | hg
    · right
      have hb := g.range.eq_bot_of_card_eq hg
      have hle : L ≤ (⊥ : Subgroup C).prod K := by
        intro z hz
        refine ⟨?_,(htop hz).2⟩
        exact hb ▸ (show z.1 ∈ g.range from ⟨⟨z,hz⟩,rfl⟩)
      apply eq_of_le_of_card_ge hle
      rw [Nat.card_congr ((⊥ : Subgroup C).prodEquiv K).toEquiv,Nat.card_prod,card_bot,one_mul,hparts]
    · let J := g.ker.map f
      have hJ : Nat.card J = Nat.card g.ker := card_map_of_injective hf
      have he := card_ker_mul_card_range g
      rw [← hJ,hg,← hparts] at he
      have hn : K ≤ normalizer (J : Set B) := by
        have hh := le_normalizer_map (H := g.ker) f
        rw [g.ker.normalizer_eq_top,← MonoidHom.range_eq_map] at hh
        exact hh
      have hh := L.card_mul_index
      rw [card_A,← hparts] at hh
      have hlarge : 7 < Nat.card K := by
        by_contra! ht
        have := Nat.mul_le_mul ht hi
        omega
      by_cases hkt : K = ⊤
      · have hkb : Nat.card K = 60 := by rw [hkt,card_top,card_B]
        have hproper := proper_normalizer (K := J) (by omega) (by omega)
        exact False.elim (hproper (top_le_iff.mp (hkt ▸ hn)))
      · have hkb := proper_card_le K hkt
        exact False.elim (normalizer_two_not_ten J K (by omega) (by omega) hn)
  · left
    apply eq_of_le_of_card_ge htop
    rw [Nat.card_congr ((⊤ : Subgroup C).prodEquiv K).toEquiv,Nat.card_prod,card_top,card_C]
    rw [h5] at hparts
    exact hparts.le

theorem half_normalizer {p : ℕ} [Fact p.Prime] (K : Subgroup B) (hk : Nat.card K = p * 2)
    (hp : ¬ p ∣ 2) (hpow : p ^ (Nat.card B).factorization p = p)
    (hsize : ∀ P : Sylow p B, Nat.card (normalizer (P : Set B)) = p*2) :
    ∃ P : Sylow p B, K = normalizer (P : Set B) := by
  let Q : Sylow p K := default
  obtain ⟨hq,hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 2) (by simpa using hk) hp
  let : Q.toSubgroup.Normal := normal_of_index_eq_two hi
  let R := Q.toSubgroup.map K.subtype
  have hr : Nat.card R = p := (card_map_of_injective K.subtype_injective).trans (by simpa using hq)
  let P : Sylow p B := Sylow.ofCard R (hr.trans hpow.symm)
  exact ⟨P,eq_of_le_of_card_ge (le_map_normalizer Q.toSubgroup) (by rw [hk,hsize])⟩

end Erdos1160.Order12600

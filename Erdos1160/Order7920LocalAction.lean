module

public import Erdos1160.Order7920FixedSylow
public import Erdos1160.PrimeOrderPermutationInventory

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order7920

theorem stabilizer_card (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 7920)
    (P X : Sylow 11 G) (hx : X ≠ P) :
    let M := normalizer (P : Set G)
    Nat.card (stabilizer M X) = 1 ∨ Nat.card (stabilizer M X) = 5 := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let M := normalizer (P : Set G)
  let S := stabilizer M X
  have hd : Nat.card S ∣ 55 := (eleven G hg P).2.2.1 ▸ S.card_subgroup_dvd_card
  have h11 : ¬ 11 ∣ Nat.card S := by
    intro hv
    obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := S) 11 hv
    let z : G := (v : M)
    have hz : orderOf z = 11 := (Subgroup.orderOf_coe (v : M)).trans ((Subgroup.orderOf_coe v).trans hv)
    let C := zpowers z
    have hc : Nat.card C = 11 := (Nat.card_zpowers _).trans hz
    have hpg : IsPGroup 11 C := IsPGroup.of_card (n := 1) (by simpa using hc)
    have he (R : Sylow 11 G) (hr : z ∈ normalizer (R : Set G)) : C = R.toSubgroup := by
      have hi := hpg.inf_normalizer_sylow R
      rw [inf_of_le_left (zpowers_le.mpr hr)] at hi
      exact eq_of_le_of_card_ge (hi.le.trans inf_le_right) ((eleven G hg R).1.trans hc.symm).le
    have hP := he P (v : M).property
    have hX := he X (Sylow.smul_eq_iff_mem_normalizer.mp (show z • X = X from v.property))
    exact hx (Sylow.ext (hX.symm.trans hP))
  exact (by decide +kernel : ∀ i ∈ (55 : ℕ).divisors, ¬11 ∣ i → i = 1 ∨ i = 5) _
    (Nat.mem_divisors.mpr ⟨hd,by decide⟩) h11

theorem five_self_normalizing (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 7920)
    (P : Sylow 11 G) (Q : Sylow 5 (normalizer (P : Set G))) :
    normalizer (Q : Set (normalizer (P : Set G))) = Q.toSubgroup := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let M := normalizer (P : Set G)
  have hm := (eleven G hg P).2.2.1
  have hq : Nat.card Q = 5 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 11) hm (by decide)).1
  let D := Q.toSubgroup.map M.subtype
  have hD : Nat.card D = 5 := (card_map_of_injective M.subtype_injective).trans hq
  let W := (Q.isPGroup'.map M.subtype).toSylow (show ¬5 ∣ D.index by rw [D.index_eq_card_div,hg,hD]; decide)
  let K := normalizer (Q : Set M)
  have h5 : 5 ∣ Nat.card K := hq ▸ card_dvd_of_le (show Q.toSubgroup ≤ K from Subgroup.le_normalizer)
  have h55 : Nat.card K ∣ 55 := hm ▸ K.card_subgroup_dvd_card
  have hK : K.map M.subtype ≤ normalizer (W : Set G) := Subgroup.le_normalizer_map M.subtype
  have hdiv := card_dvd_of_le hK
  rw [card_map_of_injective M.subtype_injective] at hdiv
  have hlim : Nat.card K ∣ 120 := by
    rcases normalizer_five_card hg W with h | h
    · exact h ▸ hdiv
    · exact (h ▸ hdiv : Nat.card K ∣ 20).trans (by decide)
  have hval := (by decide +kernel : ∀ i ∈ (55 : ℕ).divisors, 5 ∣ i → i ∣ 120 → i = 5) _
    (Nat.mem_divisors.mpr ⟨h55,by decide⟩) h5 hlim
  exact (eq_of_le_of_card_ge Subgroup.le_normalizer (hval.trans hq.symm).le).symm

end Erdos1160.Order7920

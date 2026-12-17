module

public import Erdos1160.SmallTwoGroupAutomorphisms
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.NormNum

/-!
# A characteristic odd subgroup over a normal two-subgroup

A complement of order nine is abelian. The kernel of its action on the
normal two-subgroup lies in the center. When the automorphism group of
the two-subgroup has order indivisible by nine, this kernel is nontrivial.
-/

@[expose] public section

namespace Erdos1160

private theorem eq_three_or_nine_of_dvd_nine_of_ne_one {n : ℕ}
    (hd : n ∣ 9) (hne : n ≠ 1) : n = 3 ∨ n = 9 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 9) hd
  interval_cases n <;> norm_num at *

/-- A complement of order nine has a nontrivial central three-subgroup if
the automorphism group of the normal two-subgroup has order indivisible by nine. -/
theorem exists_characteristic_three_or_nine_of_normal_two_of_aut_bound
    {W : Type*} [Group W] [Finite W] (K : Subgroup W) [K.Normal]
    (hKpow : IsPGroup 2 K) (hidx : K.index = 9)
    (hAut : ¬ 9 ∣ Nat.card (MulAut K)) :
    ∃ L : Subgroup W, L.Characteristic ∧ (Nat.card L = 3 ∨ Nat.card L = 9) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut K) := Finite.of_injective
    (fun e : MulAut K => (e : K → K)) DFunLike.coe_injective
  obtain ⟨a, hK⟩ := hKpow.exists_card_eq
  have hcop : (Nat.card K).Coprime K.index := by
    rw [hK, hidx]
    exact (by decide : Nat.Coprime 2 9).pow_left a
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hHcard : Nat.card H = 9 := hH.symm.index_eq_card.symm.trans hidx
  have hHcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3)
    (show Nat.card H = 3 ^ 2 from hHcard)
  let φ := (MulAut.conjNormal (H := K)).comp H.subtype
  have hker_prod := Subgroup.card_ker_mul_card_range φ
  have hker_dvd : Nat.card φ.ker ∣ 9 := hHcard ▸ φ.ker.card_subgroup_dvd_card
  have hker_ne_one : Nat.card φ.ker ≠ 1 := by
    intro h
    rw [h, one_mul, hHcard] at hker_prod
    exact hAut (hker_prod ▸ φ.range.card_subgroup_dvd_card)
  have hker_three : 3 ∣ Nat.card φ.ker := by
    rcases eq_three_or_nine_of_dvd_nine_of_ne_one hker_dvd hker_ne_one with h | h
    · exact h.symm ▸ dvd_rfl
    · exact h.symm ▸ (by decide : 3 ∣ 9)
  let J := φ.ker.map H.subtype
  have hJC : J ≤ Subgroup.center W := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hz
    have hact : MulAut.conjNormal (H := K) (x : W) = 1 := MonoidHom.mem_ker.mp hx
    have hKcomm : K ≤ Subgroup.centralizer {(x : W)} := by
      intro y hy
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      have he := congrArg (fun e : MulAut K => (e ⟨y, hy⟩ : W)) hact
      rw [MulAut.conjNormal_apply, MulAut.one_apply] at he
      exact (mul_inv_eq_iff_eq_mul.mp he).symm
    have hHcomm' : H ≤ Subgroup.centralizer {(x : W)} := by
      intro y hy
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (hHcomm.is_comm.comm (⟨y, hy⟩ : H) x))
    have hall : (⊤ : Subgroup W) ≤ Subgroup.centralizer {(x : W)} :=
      hH.sup_eq_top ▸ sup_le hKcomm hHcomm'
    exact Subgroup.mem_center_iff.mpr fun y =>
      Subgroup.mem_centralizer_singleton_iff.mp (hall (Subgroup.mem_top y))
  have hJcard : Nat.card J = Nat.card φ.ker :=
    Subgroup.card_map_of_injective H.subtype_injective
  have hcenter_three : 3 ∣ Nat.card (Subgroup.center W) :=
    (hJcard.symm ▸ hker_three).trans (Subgroup.card_dvd_of_le hJC)
  let S : Sylow 3 (Subgroup.center W) := Classical.choice inferInstance
  have hSthree : 3 ∣ Nat.card S := S.dvd_card_of_dvd_card hcenter_three
  have hW : Nat.card W = Nat.card K * 9 := hidx ▸ K.card_mul_index.symm
  have hSdiv : Nat.card S ∣ Nat.card K * 9 := hW ▸
    (S : Subgroup (Subgroup.center W)).card_subgroup_dvd_card.trans
      (Subgroup.center W).card_subgroup_dvd_card
  obtain ⟨b, hS⟩ := S.isPGroup'.exists_card_eq
  have hSK : (Nat.card S).Coprime (Nat.card K) := by
    rw [hS, hK]
    exact ((by decide : Nat.Coprime 3 2).pow_left b).pow_right a
  have hSnine : Nat.card S ∣ 9 := hSK.dvd_of_dvd_mul_left hSdiv
  have hSne : Nat.card S ≠ 1 := fun h => (by decide : ¬ 3 ∣ 1) (h ▸ hSthree)
  let : (S : Subgroup (Subgroup.center W)).Characteristic :=
    S.characteristic_of_normal inferInstance
  let L := (S : Subgroup (Subgroup.center W)).map (Subgroup.center W).subtype
  have hL : Nat.card L = Nat.card S :=
    Subgroup.card_map_of_injective (Subgroup.center W).subtype_injective
  exact ⟨L, inferInstance, hL.symm ▸ eq_three_or_nine_of_dvd_nine_of_ne_one hSnine hSne⟩

/-- A normal two-subgroup of order at most eight and index nine guarantees
a characteristic subgroup of order three or nine. -/
theorem exists_characteristic_three_or_nine_of_small_normal_two
    {W : Type*} [Group W] [Finite W] (K : Subgroup W) [K.Normal]
    (hKpow : IsPGroup 2 K) (hKle : Nat.card K ≤ 8) (hidx : K.index = 9) :
    ∃ L : Subgroup W, L.Characteristic ∧ (Nat.card L = 3 ∨ Nat.card L = 9) :=
  exists_characteristic_three_or_nine_of_normal_two_of_aut_bound K hKpow hidx
    (nine_not_dvd_card_mulAut_of_small_two_group hKpow hKle)

end Erdos1160

/-- info: 'Erdos1160.exists_characteristic_three_or_nine_of_normal_two_of_aut_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_characteristic_three_or_nine_of_normal_two_of_aut_bound

/-- info: 'Erdos1160.exists_characteristic_three_or_nine_of_small_normal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_characteristic_three_or_nine_of_small_normal_two

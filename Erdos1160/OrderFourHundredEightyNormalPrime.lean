module

public import Erdos1160.OrderNinetySixComparison
public import Erdos1160.OrderOneHundredSixty
import Erdos1160.NormalPrime

/-!
# Normal Sylow subgroups of order three or five at order 480
-/

@[expose] public section

namespace Erdos1160

private theorem card_actions_on_three_of_card_one_hundred_sixty_le (G : FiniteGrp.{0})
    (hG : Nat.card G = 160) : Nat.card (G →* MulAut (CyclicPrime 3)) ≤ 32 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let M := MulAut (CyclicPrime 3)
  have hM : Nat.card M = 2 := by
    rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  let : IsCyclic M := isCyclic_of_prime_card hM
  let : CommGroup M :=
    { (inferInstance : Group M) with
      mul_comm := IsCyclic.isMulCommutative.is_comm.comm }
  let P : Sylow 2 G := default
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 5) hG (by decide)
  let res (f : G →* M) := f.comp (P : Subgroup G).subtype
  have hres : Function.Injective res := by
    intro f g hfg
    let δ := f / g
    have hPker : (P : Subgroup G) ≤ δ.ker := by
      intro x hx
      change f x / g x = 1
      exact div_eq_one.mpr (DFunLike.congr_fun hfg (⟨x, hx⟩ : P))
    have hd : Nat.card δ.range ∣ 5 := by
      rw [← Subgroup.index_ker, ← hP.2]
      exact Subgroup.index_dvd_of_le hPker
    have hcard : Nat.card δ.range ∣ 2 := hM ▸ δ.range.card_subgroup_dvd_card
    have hr : Nat.card δ.range = 1 := Nat.dvd_one.mp (Nat.dvd_gcd hd hcard)
    have hb := δ.range.eq_bot_of_card_eq hr
    apply MonoidHom.ext
    intro x
    have hx : δ x ∈ δ.range := ⟨x, rfl⟩
    rw [hb, Subgroup.mem_bot] at hx
    exact div_eq_one.mp hx
  let : Finite M := Finite.of_injective
    (fun e : M => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let : Finite (G →* M) := Finite.of_injective
    (fun f : G →* M => (f : G → M)) DFunLike.coe_injective
  let : Finite (P →* M) := Finite.of_injective
    (fun f : P →* M => (f : P → M)) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective res hres).trans
    ((card_actions_on_prime_le 3 P).trans_eq hP.1)

/-- There are at most 175040 groups of order 480 with normal Sylow three subgroup. -/
theorem gWith_normal_three_four_hundred_eighty_le :
    gWith (HasNormalPrime 3) 480 ≤ 175040 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (normal_prime_classes_le_of_actions_le 3 160 32 (by decide)
    card_actions_on_three_of_card_one_hundred_sixty_le).trans
    (Nat.mul_le_mul_left 32 g_one_hundred_sixty_le)

/-- There are at most 51744 groups of order 480 with normal Sylow five subgroup. -/
theorem gWith_normal_five_four_hundred_eighty_le :
    gWith (HasNormalPrime 5) 480 ≤ 51744 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact (normal_prime_classes_le 5 96 (by decide)).trans
    (Nat.mul_le_mul_left 96 g_ninety_six_le_five_hundred_thirty_nine)

/-- info: 'Erdos1160.gWith_normal_three_four_hundred_eighty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normal_three_four_hundred_eighty_le

/-- info: 'Erdos1160.gWith_normal_five_four_hundred_eighty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normal_five_four_hundred_eighty_le

end Erdos1160

module

public import Erdos1160.MarkedBinaryCoreQuotientCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The actual exponent of the canonical quotient in the permutation census -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Mark the quotient of the chosen Sylow model by the actual kernel before counting permutation actions. -/
theorem gWith_core_free_binary_sylow_image_le_of_quotient_exponent (A : FiniteGrp.{0}) {a u q : ℕ}
    (hA : Nat.card A = 2 ^ a) (hq : Odd q) (hu : u ≤ a) :
    gWith (HasCoreFreeBinarySylowImage A) (2 ^ u * q) ≤
      2 ^ (a * (a - u) + u * q) * q.factorial ^ q.primeFactorsList.length := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I := {K : Subgroup A // K.Normal ∧ K.index = 2 ^ u}
  let (i : I) : i.val.Normal := i.2.1
  let D (i : I) := FiniteGrp.of (A ⧸ i.val)
  let C (i : I) := HasCoreFreeBinarySylowImage (D i)
  have hI : Nat.card I ≤ 2 ^ (a * (a - u)) := by
    let f (i : I) : {K : Subgroup A // (⊥ : Subgroup A) ≤ K ∧ (⊥ : Subgroup A).relIndex K = 2 ^ (a - u)} :=
      ⟨i.1, bot_le, by
        rw [Subgroup.relIndex_bot_left]
        apply Nat.eq_of_mul_eq_mul_right (m := 2 ^ u) (Nat.two_pow_pos u)
        calc
          _ = Nat.card i.1 * i.1.index := congrArg (Nat.card i.1 * ·) i.2.2.symm
          _ = Nat.card A := i.1.card_mul_index
          _ = _ := by rw [hA, ← pow_add, Nat.sub_add_cancel hu]⟩
    have h := (Nat.card_le_card_of_injective f (fun _ _ he => Subtype.ext (congrArg (fun z : {K : Subgroup A // (⊥ : Subgroup A) ≤ K ∧ (⊥ : Subgroup A).relIndex K = 2 ^ (a - u)} => z.val) he))).trans
      (card_overgroups_of_relIndex_le (⊥ : Subgroup A) (Nat.two_pow_pos (a - u)).ne')
    simpa only [hA, Nat.prime_two.primeFactorsList_pow, List.length_replicate, pow_mul] using h
  have hh (i : I) := gWith_core_free_binary_sylow_image_le (a := u) (u := u) (D i) (i.val.index_eq_card.symm.trans i.2.2) hq
  let : Fintype I := Fintype.ofFinite I
  have hc := Higman.gWith_le_sum_of_order_cover C (n := 2 ^ u * q) (P := HasCoreFreeBinarySylowImage A) (by
    rintro G hG ⟨P, hcore, f, hf⟩
    let e := QuotientGroup.quotientKerEquivOfSurjective f hf
    have hi : f.ker.index = 2 ^ u := f.ker.index_eq_card.trans ((Nat.card_congr e.toEquiv).trans
      (sylow_card_index_of_card_eq_prime_pow_mul P hG hq.not_two_dvd_nat).1)
    exact ⟨⟨f.ker, inferInstance, hi⟩, P, hcore, e.toMonoidHom, e.surjective⟩)
  apply hc.trans
  calc
    _ ≤ ∑ _ : I, 2 ^ (u * q) * q.factorial ^ q.primeFactorsList.length := sum_le_sum (fun i _ => hh i)
    _ = Nat.card I * (2 ^ (u * q) * q.factorial ^ q.primeFactorsList.length) := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card, Nat.cast_id]
    _ ≤ _ := (Nat.mul_le_mul_right _ hI).trans_eq (by rw [← mul_assoc, ← pow_add])

end Erdos1160

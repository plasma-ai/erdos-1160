module

public import Erdos1160.FrattiniSylowTwo
public import Erdos1160.NormalizerSylowTwo

import Erdos1160.DihedralBinaryKernelCount

/-!
# Automorphism subgroup bounds for the order-1152 core count
-/

@[expose] public section

namespace Erdos1160

/-- At rank at most five the three-primary part of the binary
Frattini action is at most nine. -/
theorem card_sylow_three_mulAut_le_nine_of_rank {N : Type} [Group N] [Finite N]
    (hN : IsPGroup 2 N) (hR : Group.rank N ≤ 5) (S : Sylow 3 (MulAut N)) :
    Nat.card S ≤ 9 := by
  have hcap (j : Fin 6) : 3 ^ (j.val / 2 + (j.val / 2).factorial.factorization 3) ≤ 9 := by
    revert j
    decide +kernel
  exact (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini hN S)).trans
    (hcap ⟨Group.rank N, Nat.lt_succ_of_le hR⟩)

/-- The coarse squared-rank Sylow two bound also bounds the chosen subgroup
of an odd action normalizer. -/
theorem card_normalizerSylowTwo_le_two_pow {N : Type} [Group N] [Finite N] {n : ℕ}
    (hN : Nat.card N = 2 ^ n) (U : Subgroup (MulAut N)) :
    Nat.card (normalizerSylowTwo U) ≤ 2 ^ (n ^ 2 / 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N))
    DFunLike.coe_injective
  obtain ⟨S, hS⟩ := (isPGroup_normalizerSylowTwo U).exists_le_sylow
  exact (Subgroup.card_le_of_le hS).trans (card_sylow_two_mulAut_le_of_card N hN S)

/-- An order-32 kernel has a Sylow two automorphism bound of (2^{10}). -/
theorem card_normalizerSylowTwo_order32_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 32) (U : Subgroup (MulAut N)) :
    Nat.card (normalizerSylowTwo U) ≤ 2 ^ 10 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N))
    DFunLike.coe_injective
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 5) hN
  let d := Group.rank N
  let f := frattiniQuotientMulAut N
  obtain ⟨S, hUS⟩ := (isPGroup_normalizerSylowTwo U).exists_le_sylow
  obtain ⟨T, hST⟩ := (S.isPGroup'.map f).exists_le_sylow
  let t : Set (MulAut (N ⧸ frattini N)) := T
  let j (s : S) : (f ⁻¹' t : Set (MulAut N)) :=
    ⟨s, hST (Subgroup.mem_map_of_mem f s.property)⟩
  have hj : Function.Injective j := by
    intro a b h
    exact Subtype.ext (congrArg (fun r : (f ⁻¹' t : Set (MulAut N)) => (r : MulAut N)) h)
  have ht : Nat.card t = 2 ^ (d * (d - 1) / 2) := by
    change Nat.card T = _
    rw [T.card_eq_multiplicity, card_mulAut_frattini_quotient_eq_glCard hp,
      Higman.factorization_glCard_two]
  have hd := rank_le_of_card_two_pow N (a := 5) hN
  have hdCap (q : Fin 6) : q.val * (q.val - 1) / 2 + q.val * (5 - q.val) ≤ 10 := by
    revert q
    decide +kernel
  calc
    _ ≤ Nat.card S := Subgroup.card_le_of_le hUS
    _ ≤ Nat.card (f ⁻¹' t : Set (MulAut N)) := Nat.card_le_card_of_injective j hj
    _ ≤ Nat.card t * 2 ^ (d * (5 - d)) := card_preimage_frattiniQuotientMulAut_le N hp hN t
    _ = 2 ^ (d * (d - 1) / 2 + d * (5 - d)) := by rw [ht, ← pow_add]
    _ ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (hdCap ⟨d, Nat.lt_succ_of_le hd⟩)

end Erdos1160

module

public import Erdos1160.Order20160ThreeCounts
public import Erdos1160.PrimeSylowElements
public import Erdos1160.SimpleAbelianSylowTransfer

/-!
# Transfer in the centralizer of a three-element

If the Sylow normalizer has order eighteen, its intersection with
the centralizer is the Sylow subgroup itself. Transfer then gives a
normal complement in the centralizer.
-/

@[expose] public section

open Subgroup
open scoped IsMulCommutative

namespace Erdos1160.Order20160

local instance threeTransfer : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

set_option maxHeartbeats 3600000

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem three_complement (hG : Nat.card G = 20160) (ht : Nat.card (Sylow 3 G) = 1120)
    (P : Sylow 3 G) {x : G} (hx : x ∈ P) (hx' : x ≠ 1) :
    let C := centralizer ({x} : Set G)
    ∃ K : Subgroup C, K.Normal ∧ Nat.card K ∣ 2240 ∧
      Nat.card C = 9 * Nat.card K ∧
      Nat.card {Q : Sylow 3 G // x ∈ Q} ≤ Nat.card K := by
  let C := centralizer ({x} : Set G)
  let N := normalizer (P : Set G)
  have hP (Q : Sylow 3 G) :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 2240) hG (by decide)
  have hc (Q : Sylow 3 G) (hq : x ∈ Q) : Q.toSubgroup ≤ C := by
    let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hP Q).1
    exact Q.le_centralizer.trans (centralizer_le (Set.singleton_subset_iff.mpr hq))
  let A := P.subtype (hc P hx)
  have hA : Nat.card A = 9 :=
    (Nat.card_congr (subgroupOfEquivOfLe (hc P hx)).toEquiv).trans (hP P).1
  have hN : Nat.card N = 18 := by
    have he := N.card_mul_index
    rw [← P.card_eq_index_normalizer, ht, hG] at he
    omega
  let M := normalizer (A : Set C)
  have hle : M.map C.subtype ≤ N := by
    have he : M = N.subgroupOf C := (subgroupOf_normalizer_eq (hc P hx)).symm
    rw [he]
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have hne : M.map C.subtype ≠ N := by
    intro he
    have hNC : N ≤ C := he ▸ Subgroup.map_subtype_le M
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hP P).1
    have hproper : P.toSubgroup ≠ ⊤ := by
      intro he
      have hp := (hP P).1
      rw [he, card_top, hG] at hp
      contradiction
    exact hx' (eq_one_of_centralizes_abelian_sylow_normalizer P hproper hx
      (mem_centralizer_iff.mpr fun g hg =>
        (mem_centralizer_iff.mp (hNC hg) x (Set.mem_singleton x)).symm))
  have hlt := card_lt_of_lt (lt_of_le_of_ne hle hne)
  rw [card_map_of_injective C.subtype_injective, hN] at hlt
  have hd := card_dvd_of_le (show A.toSubgroup ≤ M from A.le_normalizer)
  rw [hA] at hd
  have hM : M = A.toSubgroup :=
    (eq_of_le_of_card_ge A.le_normalizer (by change Nat.card M ≤ Nat.card A; omega)).symm
  let : IsMulCommutative A := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hA
  have hcent : M ≤ centralizer (A : Set C) := hM ▸ A.le_centralizer
  let K := (MonoidHom.transferSylow A hcent).ker
  have hcomp : K.IsComplement' A.toSubgroup := MonoidHom.ker_transferSylow_isComplement' A hcent
  have hk : Nat.card K = A.index := hcomp.index_eq_card.symm
  have hmul : Nat.card C = 9 * Nat.card K := by rw [hk, ← hA, A.card_mul_index]
  have hdiv : Nat.card K ∣ 2240 := by
    rw [hk, ← (hP P).2]
    exact ⟨C.index, (relIndex_mul_index (hc P hx)).symm⟩
  refine ⟨K, inferInstance, hdiv, hmul, ?_⟩
  let f (Q : {Q : Sylow 3 G // x ∈ Q}) := Q.val.subtype (hc Q.val Q.property)
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (Sylow.subtype_injective he)
  rw [hk]
  exact (Nat.card_le_card_of_injective f hi).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero A.toSubgroup.index_ne_zero_of_finite) A.card_dvd_index)

end Erdos1160.Order20160

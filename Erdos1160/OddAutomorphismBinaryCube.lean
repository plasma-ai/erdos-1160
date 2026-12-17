module

public import Erdos1160.OddGLBinaryCube
public import Erdos1160.SolvableOddAutomorphism
import all Erdos1160.AbelianSylowAut

/-! # Binary automorphisms of solvable groups of odd order -/

@[expose] public section

namespace Erdos1160

private theorem odd_nilpotent_mulAut_binary_cube_le {H : Type*} [Group H] [Finite H]
    [Group.IsNilpotent H] (hH : Odd (Nat.card H)) (S : Sylow 2 (MulAut H)) :
    Nat.card S ^ 3 ≤ Nat.card H ^ 5 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I := (Nat.card H).primeFactors
  let P (p : I) : Sylow p H := primarySylow p
  let (p : I) := primarySylow_characteristic (H := H) p
  let (p : I) : Finite (MulAut (P p)) :=
    Finite.of_injective (fun e : MulAut (P p) => (e : P p → P p)) DFunLike.coe_injective
  let f (p : I) : MulAut H →* MulAut (P p) := MulAut.characteristic (P p).toSubgroup
  have hT (p : I) : ∃ T : Sylow 2 (MulAut (P p)), S.toSubgroup.map (f p) ≤ T :=
    (S.isPGroup'.map (f p)).exists_le_sylow
  choose T hT using hT
  let j : S →* (∀ p : I, T p) := MonoidHom.pi fun p =>
    ((f p).domRestrict S.toSubgroup).codRestrict (T p).toSubgroup
      (fun a => hT p (Subgroup.mem_map_of_mem (f p) a.property))
  have hj : Function.Injective j := by
    intro a b hab
    apply Subtype.ext
    apply primaryRestriction_injective
    funext p
    exact congrArg Subtype.val (congrFun hab p)
  have hT (p : I) : Nat.card (T p) ^ 3 ≤ Nat.card (P p) ^ 5 := by
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.property
    have hp2 : (p : ℕ) ≠ 2 := fun h => hH.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors p.property)
    let : Fact (Nat.Prime (p : ℕ)) := ⟨hp⟩
    obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates (P p).isPGroup'
    obtain ⟨R, f, hf⟩ := frattini_odd_sylow_two_gl_embedding hp2 (P p).isPGroup' (T p) e
    have hd : (p : ℕ) ^ d ≤ Nat.card (P p) := Nat.le_of_dvd Nat.card_pos (prime_frattini_dimension_dvd_card e)
    exact ((Nat.pow_le_pow_left (Nat.card_le_card_of_injective f hf) 3).trans
      (card_sylow_two_gl_prime_cube_le hp hp2 d R)).trans (Nat.pow_le_pow_left hd 5)
  calc
    _ ≤ Nat.card (∀ p : I, T p) ^ 3 := Nat.pow_le_pow_left (Nat.card_le_card_of_injective j hj) 3
    _ = ∏ p : I, Nat.card (T p) ^ 3 := by rw [Nat.card_pi, Finset.prod_pow]; rfl
    _ ≤ ∏ p : I, Nat.card (P p) ^ 5 := Finset.prod_le_prod fun p _ => hT p
    _ = (∏ p : I, Nat.card (P p)) ^ 5 := Finset.prod_pow _ _ _
    _ = _ := congrArg (· ^ 5) primarySylow_card_product

universe u

/-- The cube of a binary Sylow order in the automorphism group of any finite solvable
odd-order group is bounded by the fifth power of the group order. -/
theorem card_sylow_two_mulAut_odd_solvable_cube_le
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]
    (hG : Odd (Nat.card G)) (S : Sylow 2 (MulAut G)) :
    Nat.card S ^ 3 ≤ Nat.card G ^ 5 := by
  induction hcard : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    rcases subsingleton_or_nontrivial G with h | h
    · let : Subsingleton G := h
      simpa only [hcard] using odd_nilpotent_mulAut_binary_cube_le hG S
    · let : Nontrivial G := h
      let N := commutator G
      let : N.Characteristic := inferInstanceAs ((commutator G).Characteristic)
      have hN : Odd (Nat.card N) := hG.of_dvd_nat N.card_subgroup_dvd_card
      have hQ : Odd (Nat.card (G ⧸ N)) := hG.of_dvd_nat N.card_quotient_dvd_card
      have hlt : Nat.card N < n :=
        (Subgroup.card_lt_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial G)).trans_eq
          (Subgroup.card_top.trans hcard)
      obtain ⟨A, B, f, hf⟩ := exists_sylow_two_mulAut_embedding N hN S
      have hA : Nat.card A ^ 3 ≤ Nat.card N ^ 5 := ih (Nat.card N) hlt hN A rfl
      have hB : Nat.card B ^ 3 ≤ Nat.card (G ⧸ N) ^ 5 := by
        let : CommGroup (G ⧸ N) := inferInstanceAs (CommGroup (Abelianization G))
        exact odd_nilpotent_mulAut_binary_cube_le hQ B
      calc
        _ ≤ Nat.card (A × B) ^ 3 := Nat.pow_le_pow_left (Nat.card_le_card_of_injective f hf) 3
        _ = Nat.card A ^ 3 * Nat.card B ^ 3 := by rw [Nat.card_prod, mul_pow]
        _ ≤ Nat.card N ^ 5 * Nat.card (G ⧸ N) ^ 5 := Nat.mul_le_mul hA hB
        _ = _ := by
          rw [← mul_pow, show Nat.card (G ⧸ N) = N.index from rfl, N.card_mul_index, hcard]

end Erdos1160

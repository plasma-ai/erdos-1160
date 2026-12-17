module

public import Erdos1160.KleinPrimeCentralizer
public import Erdos1160.Order29484Normalizer

/-!
# The nontrivial complement at thirteen

With a centralizer of order 39, the complement of the Sylow subgroup
has order three. Its normalizer contains an involution. A character of
odd degree at most thirteen on the involution section would have a
nonzero fixed rank smaller than thirteen. The prime degree bound
then forces the degree to be at least 26.
-/

@[expose] public section

open Subgroup Erdos1160.CharacterRows

namespace Erdos1160.Klein

local instance kleinThirteenPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

private theorem large_degree {P : Sylow 2 G} {t : G} {K : Subgroup G} {h : ℕ}
    (S : Section P t K h) (hG : Nat.card G = 29484) (hns : ¬ Group.IsSolvable G)
    (Q : Sylow 13 G) (hC : Nat.card (centralizer (Q : Set G)) = 39)
    (χ : Irr G) (hne : χ ≠ Irr.one) (hpos : 0 < fixedRank χ K.subtype)
    (ho : ¬ 2 ∣ χ.degreeNat) : 13 < χ.degreeNat := by
  obtain ⟨hQ, hN, _⟩ := thirteen_29484 hG hns Q
  exact S.degree_gt_prime hns Q hQ (by rw [hN]; decide) (c := 3) hC
    (by decide) (by decide) χ hne hpos ho

theorem self_centralizing_29484 (hG : Nat.card G = 29484) (hns : ¬ Group.IsSolvable G)
    (Q : Sylow 13 G) : Nat.card Q = 13 ∧ Nat.card (centralizer (Q : Set G)) = 13 ∧
      Nat.card (normalizer (Q : Set G)) = 13 * 6 := by
  obtain ⟨hQ, hN, hc⟩ := thirteen_29484 hG hns Q
  refine ⟨hQ, hc.resolve_right (fun hC => ?_), hN⟩
  have h := possible_of_simple (m := 7371) (by decide) (by decide) hG hns
    (fun _ d => decide (d ≠ 7 ∧ d ≠ 13)) (by
      intro P t K h S χ hne hpos
      apply decide_eq_true
      have hd := large_degree S hG hns Q hC χ hne hpos
      constructor
      · intro he
        have := hd (by rw [he]; decide)
        omega
      · intro he
        have := hd (by rw [he]; decide)
        omega)
  exact Bool.false_ne_true (section_29484_degree.symm.trans h.test)

end Erdos1160.Klein

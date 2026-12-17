module

public import Erdos1160.SimpleSectionsOfExtensions
public import Erdos1160.SolvableCentralizerRadicalSection
import all Erdos1160.BinaryCoreCentralizerAction

/-! # Simple sections detected by the centralizer or the binary Frattini action -/

public section

namespace Erdos1160

/-- A nonsolvable simple section occurs in the radical quotient of the centralizer image
or in the automorphism group of the Frattini quotient of the binary core. -/
theorem simpleSection_centralizer_or_frattini {G S : Type} [Group G] [Finite G]
    [Group S] [IsSimpleGroup S] (P : Sylow 2 G) (hn : ¬ Group.IsSolvable S)
    (h : IsGroupSection S G) :
    IsGroupSection S (binaryCoreCentralizerImage P ⧸ solvableRadical (binaryCoreCentralizerImage P)) ∨
      IsGroupSection S (MulAut (P.normalCore ⧸ frattini P.normalCore)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := P.normalCore
  have hK : IsPGroup 2 K := P.isPGroup'.to_le P.normalCore_le
  let : Group.IsNilpotent K := hK.isNilpotent
  have hD : IsGroupSection S (G ⧸ K) := (h.ker_or_target (QuotientGroup.mk' K)).resolve_left (by
    rw [QuotientGroup.ker_mk']
    exact fun hs => hn hs.isSolvable)
  obtain ⟨φ,hφ⟩ := exists_binary_core_outer_kernel P
  rcases hD.ker_or_target φ with hW | houter
  · left
    rw [hφ] at hW
    let R := solvableRadical (binaryCoreCentralizerImage P)
    exact (hW.ker_or_target (QuotientGroup.mk' R)).resolve_left (by
      rw [QuotientGroup.ker_mk']
      exact fun hs => hn hs.isSolvable)
  · right
    let : Finite (MulAut K) :=
      Finite.of_injective (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
    let ψ := outerFrattiniAction K hK
    let : Group.IsNilpotent ψ.ker := (isPGroup_ker_outerFrattiniAction hK).isNilpotent
    exact (houter.ker_or_target ψ).resolve_left (fun hs => hn hs.isSolvable)

/-- A simple section larger than all the nonsolvable centralizer sections has order
dividing both the ambient group order and the binary linear group order. -/
theorem large_simple_section_dvd_binary_gcd {G S : Type} [Group G] [Finite G]
    [Group S] [Finite S] [IsSimpleGroup S] {B : ℕ} (P : Sylow 2 G)
    (hn : ¬ Group.IsSolvable S) (h : IsGroupSection S G)
    (hW : HasBoundedSimpleSections B (binaryCoreCentralizerImage P)) (hsize : B < Nat.card S) :
    Nat.card S ∣ (Nat.card G).gcd (Higman.glCard (Group.rank P.normalCore)) := by
  have hlinear := (simpleSection_centralizer_or_frattini P hn h).resolve_left (by
    intro hc
    let R := solvableRadical (binaryCoreCentralizerImage P)
    have hsection := IsGroupSection.of_surjective (QuotientGroup.mk' R)
      (QuotientGroup.mk'_surjective _) hc
    exact (not_le_of_gt hsize) (hW S hn hsection))
  have hd := hlinear.card_dvd
  rw [card_mulAut_frattini_quotient_eq_glCard (P.isPGroup'.to_le P.normalCore_le)] at hd
  exact Nat.dvd_gcd h.card_dvd hd

end Erdos1160

/-- info: 'Erdos1160.simpleSection_centralizer_or_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simpleSection_centralizer_or_frattini

/-- info: 'Erdos1160.large_simple_section_dvd_binary_gcd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.large_simple_section_dvd_binary_gcd

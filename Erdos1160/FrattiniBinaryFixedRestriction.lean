module

public import Erdos1160.BinaryFixedRestrictionCount
public import Erdos1160.OuterSylowTwoPowerRankBound
import Erdos1160.FixedSylowExtensionFiber

/-! # Linear actions on the actual Frattini quotient with fixed subgroup restriction -/

@[expose] public section

namespace Erdos1160

/-- Transport fixed restrictions through binary Frattini coordinates, including the actual automorphism count. -/
theorem card_hom_fixed_frattini_restriction_le_of_linear
    {G N : Type} [Group G] [Finite G] [Group N] [Finite N] {r : ℕ} (hN : Nat.card N = 2 ^ r) (P : Subgroup G)
    (hlinear : ∀ (ρ : P →* MulAut (Multiplicative (Fin (Group.rank N) → ZMod 2))),
      Nat.card {φ : G →* MulAut (Multiplicative (Fin (Group.rank N) → ZMod 2)) // φ.comp P.subtype = ρ} ≤
        Nat.card (Fin (Group.rank N) → ZMod 2) ^ P.index * Nat.card (MulAut (Multiplicative (Fin (Group.rank N) → ZMod 2))))
    (ρ : P →* MulAut (N ⧸ frattini N)) :
    Nat.card {φ : G →* MulAut (N ⧸ frattini N) // φ.comp P.subtype = ρ} ≤
      2 ^ (P.index * Group.rank N + (Group.rank N) ^ 2) := by
  classical
  let d := Group.rank N
  let V := Fin d → ZMod 2
  let D := N ⧸ frattini N
  let h := IsPGroup.of_card (n := r) hN
  obtain ⟨e⟩ := frattini_binary_coordinates h
  let E := MulAut.congr e
  let F (φ : {φ : G →* MulAut D // φ.comp P.subtype = ρ}) :
      {ψ : G →* MulAut (Multiplicative V) // ψ.comp P.subtype = E.toMonoidHom.comp ρ} :=
    ⟨E.toMonoidHom.comp φ.1, by rw [MonoidHom.comp_assoc, φ.2]⟩
  let : Finite (MulAut (Multiplicative V)) := Finite.of_injective (fun f : MulAut (Multiplicative V) => (f : _ → _)) DFunLike.coe_injective
  let : Finite (G →* MulAut (Multiplicative V)) := Finite.of_injective (fun f : G →* MulAut (Multiplicative V) => (f : _ → _)) DFunLike.coe_injective
  have hF : Function.Injective F := by
    intro φ ψ he
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    exact E.injective (DFunLike.congr_fun (congrArg Subtype.val he) g)
  have hV : Nat.card V = 2 ^ d := by simp [V, Nat.card_eq_fintype_card]
  have hA : Nat.card (MulAut (Multiplicative V)) ≤ 2 ^ (d ^ 2) :=
    by simpa only [pow_mul, pow_two] using card_mulAut_le_of_card_two_pow (Multiplicative V) (show Nat.card (Multiplicative V) = 2 ^ d from hV)
  exact (Nat.card_le_card_of_injective F hF).trans ((hlinear (E.toMonoidHom.comp ρ)).trans (by
    change Nat.card V ^ P.index * Nat.card (MulAut (Multiplicative V)) ≤ 2 ^ (P.index * d + d ^ 2)
    rw [hV, pow_add, ← pow_mul, Nat.mul_comm d P.index]
    exact Nat.mul_le_mul_left _ hA))

end Erdos1160

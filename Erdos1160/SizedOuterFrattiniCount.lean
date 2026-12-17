module

public import Erdos1160.SizedBinaryFixedRestriction
public import Erdos1160.UniformBinaryActionCount
import all Erdos1160.FixedSylowExtensionFiber
import all Erdos1160.FixedSylowQuotientCount

/-! # Dimension-sensitive outer actions for a binary kernel -/

@[expose] public section

namespace Erdos1160

/-- A fixed restriction leaves one binary square and one degree-rank power of the odd index. -/
theorem card_outer_hom_fixed_restriction_le_sized {G N : Type} [Group G] [Finite G] [Group N] [Finite N]
    {r : ℕ} (hN : Nat.card N = 2 ^ r) (P : Subgroup G) (ho : Odd P.index)
    (ρ : P →* MulAut N ⧸ (MulAut.conj : N →* MulAut N).range) :
    Nat.card {φ : G →* MulAut N ⧸ (MulAut.conj : N →* MulAut N).range // φ.comp P.subtype = ρ} ≤
      (3 * P.index) ^ r * 2 ^ (r ^ 2) := by
  classical
  let d := Group.rank N
  let V := Fin d → ZMod 2
  let D := N ⧸ frattini N
  let hp := IsPGroup.of_card (n := r) hN
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let E := MulAut.congr e
  let σ := (outerFrattiniAction N hp).comp ρ
  let F (φ : {φ : G →* MulAut D // φ.comp P.subtype = σ}) :
      {ψ : G →* MulAut (Multiplicative V) // ψ.comp P.subtype = E.toMonoidHom.comp σ} :=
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
  have hA : Nat.card (MulAut (Multiplicative V)) ≤ 2 ^ (d ^ 2) := by
    simpa only [pow_mul, pow_two] using card_mulAut_le_of_card_two_pow (Multiplicative V) (show Nat.card (Multiplicative V) = 2 ^ d from hV)
  have hd : d ≤ r := rank_le_of_card_two_pow N hN
  have hD : Module.finrank (ZMod 2) V = d := by simp [V]
  have hl := card_binary_aut_fixed_restriction_le_sized P ho (E.toMonoidHom.comp σ)
  rw [hD] at hl
  apply (card_outer_hom_fixed_restriction_le_frattini P ho hp hN ρ).trans
  apply (Nat.mul_le_mul_right _ ((Nat.card_le_card_of_injective F hF).trans (hl.trans (Nat.mul_le_mul_left _ hA)))).trans
  rw [Nat.mul_assoc, ← pow_add]
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by have := ho.pos; omega) hd) (Nat.pow_le_pow_right (by decide) ?_)
  change d ^ 2 + d * (r - d) ≤ r ^ 2
  rw [pow_two, pow_two, ← mul_add, Nat.add_sub_of_le hd]
  exact Nat.mul_le_mul_right _ hd

/-- With both the Sylow model and the core-free quotient fixed the cost retains the actual binary kernel exponent. -/
theorem gWith_fixed_binary_model_le_sized (A D : FiniteGrp.{0}) {a u q : ℕ}
    (hA : Nat.card A = 2 ^ a) (hD : Nat.card D = 2 ^ u * q) (hq : Odd q) (hu : u ≤ a) :
    gWith (fun E => ∃ g : E →* D, Function.Surjective g ∧ ∃ T : Sylow 2 E, Nonempty (A ≃* T)) (2 ^ a * q) ≤
      2 ^ (a * u + (a - u) ^ 2) * (3 * q) ^ (a - u) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (gWith_le_of_fixed_sylow_two_and_quotient_of_marked_fibers A D hA hD hq hu
    (B := (3 * q) ^ (a - u) * 2 ^ ((a - u) ^ 2)) ?_).trans_eq ?_
  · intro N hN P E₀ _ R
    apply fixed_sylow_two_restrict_count_of_hom_bound N D hN P R
    intro ρ
    have hi := (sylow_card_index_of_card_eq_prime_pow_mul P hD hq.not_two_dvd_nat).2
    simpa only [hi] using card_outer_hom_fixed_restriction_le_sized hN P.toSubgroup (hi.symm ▸ hq) ρ
  · rw [pow_add]
    ac_rfl

end Erdos1160

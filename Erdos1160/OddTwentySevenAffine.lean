module

public import Erdos1160.Order27648MarkedCount
import all Erdos1160.Order27648MarkedCount
import all Erdos1160.SolvableOddCoreGenerators
import Erdos1160.GroupExtensionRank
import Erdos1160.PrimeSquareAutOrder
import all Erdos1160.PrimeSquareBinaryInterval
import Erdos1160.RestrictedKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.DihedralBinaryKernelCount

/-!
# Binary Sylow subgroups above the affine plane group

The image in the linear group needs at most two generators. Its
order is sixteen, so a Sylow subgroup of order `2 ^ a` upstairs
needs at most `a - 2` generators.
-/

@[expose] public section

namespace Erdos1160.CubeInterval


set_option exponentiation.threshold 512

local instance : Finite Order27648Affine :=
  Nat.finite_of_card_ne_zero (order27648_affine_card ▸ (by decide : 432 ≠ 0))

private theorem rank_sylow {a : ℕ} {E : Type} [Group E] [Finite E]
    (hE : Nat.card E = 2 ^ a * 27) (f : E →* Order27648Affine) (hf : Function.Surjective f)
    (T : Sylow 2 E) (ha : 4 ≤ a) : Group.rank T ≤ a - 2 := by
  let π : Order27648Affine →* MulAut Order27648Plane := SemidirectProduct.rightHom
  have hπ : Function.Surjective π := fun x => ⟨SemidirectProduct.inr x, rfl⟩
  let F := (π.comp f).comp T.toSubgroup.subtype
  let U := T.mapSurjective (f := π.comp f) (hπ.comp hf)
  have hc : Nat.card (MulAut Order27648Plane) = 48 := by
    rw [card_mulAut_elementary_plane]
    decide
  have hu : Nat.card U = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul U (a := 4) (k := 3) hc (by decide)).1
  have he : F.range = U.toSubgroup := by
    rw [show F = (π.comp f).comp T.toSubgroup.subtype from rfl, MonoidHom.range_comp,
      Subgroup.range_subtype]
    rfl
  have hR : Nat.card F.range = 16 := by rw [he]; exact hu
  have hk : Nat.card F.ker = 2 ^ (a - 4) := by
    have ht := (sylow_card_index_of_card_eq_prime_pow_mul T hE (by decide : ¬ 2 ∣ 27)).1
    have h := Subgroup.card_ker_mul_card_of_surjective F.rangeRestrict_surjective
    rw [MonoidHom.ker_rangeRestrict, hR, ht] at h
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 16) (h.trans (by
      change 2 ^ a = 2 ^ (a - 4) * 2 ^ 4
      rw [← pow_add, Nat.sub_add_cancel ha]))
  have hr : Group.rank F.range ≤ 2 := by
    have hp : Nat.card Order27648Plane = 9 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
    obtain ⟨g, hg⟩ := exists_generating_pair_of_order_nine_action
      (IsPGroup.of_card (n := 4) hR) hp F.range.subtype F.range.subtype_injective
    simpa only [Nat.card_fin] using rank_le_of_closure_range_eq_top g hg
  exact (rank_le_rank_ker_add_rank_range F).trans
    ((Nat.add_le_add (rank_le_of_card_two_pow F.ker hk) hr).trans (by omega))

theorem affine_le {a : ℕ} (ha : 11 ≤ a) (ha' : a ≤ 13) :
    gWith HasOrder27648AffineQuotient (2 ^ a * 27) ≤
      (if a = 11 then 2 ^ 192 else if a = 12 then 2 ^ 240 else 2 ^ 294) := by
  let P (A E : FiniteGrp.{0}) := ∃ f : E →* Order27648Affine, Function.Surjective f ∧
    ∃ T : Sylow 2 E, Nonempty (A ≃* T)
  let B := 2 ^ ((a - 4) ^ 2) * 243 ^ 2
  have hw : ∀ d : Fin (a - 4 + 1),
      3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ 243 := by
    interval_cases a <;> decide +kernel
  have hB (A : FiniteGrp.{0}) (hA : Nat.card A = 2 ^ a) (hr : Group.rank A ≤ a - 2) :
      gWith (P A) (2 ^ a * 27) ≤ 2 ^ ((a - 2) * 4) * B := by
    refine (marked_sylow_rank_le A Order27648Affine (a := a) (u := 4) (q := 27) hA
      order27648_affine_card (by decide) (by omega)
      (fun N hN T _ _ R => marked_fiber_le (by decide : 0 < 243) hw N hN _
        order27648_affine_card affine_sylow_rank T R)).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ hr))
  have h := gWith_by_restricted_kernel_le (fun A => Group.rank A ≤ a - 2) P
    (2 ^ a) (2 ^ a * 27) _ (by
      rintro _ _ _ e ⟨f, hf, T, ⟨u⟩⟩
      exact ⟨f, hf, T, ⟨e.trans u⟩⟩) hB
  refine (Higman.gWith_le_of_order_cover ?_).trans (h.trans
    ((Nat.mul_le_mul_right _ ((Set.ncard_le_ncard (Set.image_mono fun _ h => h.1)
      (classes_finite _)).trans (SquareKernel.kernels_le a ha'))).trans ?_))
  · rintro E hE ⟨f, hf⟩
    let T : Sylow 2 E := default
    exact ⟨FiniteGrp.of T, (sylow_card_index_of_card_eq_prime_pow_mul T hE
      (by decide : ¬ 2 ∣ 27)).1, rank_sylow hE f hf T (by omega), f, hf, T, ⟨MulEquiv.refl _⟩⟩
  · dsimp [B]
    interval_cases a <;> decide +kernel

end Erdos1160.CubeInterval

/-- info: 'Erdos1160.CubeInterval.affine_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CubeInterval.affine_le

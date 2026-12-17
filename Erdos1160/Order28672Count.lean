module

public import Erdos1160.SevenDihedralHighRankCount
import Erdos1160.Order3584DihedralStructure
public import Erdos1160.Order12288Count
public import Erdos1160.DyadicThreeCarry
import all Erdos1160.Order12288MixedSylowCount
import Erdos1160.Order3584NormalSylow
import all Erdos1160.Order3584RankEightDihedral

@[expose] public section

open CategoryTheory Finset GroupExtension

namespace Erdos1160

local instance order28672PrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem seven_sylow_card_le_of_rank_le_twelve {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N)
    (T : Sylow 7 (MulAut N)) (hr : Group.rank N ≤ 12) :
    Nat.card T ≤ 7 ^ (Group.rank N / 3) := by
  have h := Nat.le_of_dvd (pow_pos Nat.prime_seven.pos _)
    (card_sylow_mulAut_dvd_gl_prime_part (by decide : 7 ≠ 2) hN T)
  rw [Higman.factorization_glCard_odd_period (p := 7) (e := 3) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)] at h
  have hzero : ∀ i : Fin 5, i.val.factorial.factorization 7 = 0 := by decide +kernel
  rwa [hzero ⟨Group.rank N / 3, by omega⟩, add_zero] at h

private theorem normal_sylow_two_28672_le : gWith HasNormalSylowTwo 28672 ≤ 401 * g 4096 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 7 12 401 (by decide)
  intro P hP
  let S : Sylow 7 (MulAut P) := default
  have hr := rank_le_of_card_two_pow P (a := 12) hP
  have hs : Nat.card S ≤ 2401 := (seven_sylow_card_le_of_rank_le_twelve (IsPGroup.of_card hP) S hr).trans
    (Nat.pow_le_pow_right Nat.prime_seven.pos (show Group.rank P / 3 ≤ 4 by omega))
  let : Finite (MulAut P) := Finite.of_injective
    (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) := Finite.of_injective
    (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup)) SetLike.coe_injective
  let C := Multiplicative (ZMod 7)
  have hC : Nat.card C = 7 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = 7}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := (prime_subgroups_card_bound (G := S.toSubgroup) (p := 7)).trans hs
  rw [show Nat.card A = Nat.card {H : Subgroup S.toSubgroup // Nat.card H = 7} + 1 by
    exact Finite.card_option]
  norm_num at hcount ⊢
  omega

/-- Both nonnormal Sylow subgroups give a dihedral quotient with an order-2048 kernel
of generator rank at least six. -/
theorem order28672_mixed_dihedral_extension (E : FiniteGrp.{0}) (hE : Nat.card E = 28672)
    (h2 : ¬ HasNormalSylowTwo E) (h7 : ¬ HasNormalPrime 7 E) :
    ∃ N : FiniteGrp.{0}, Nat.card N = 2048 ∧ 6 ≤ Group.rank N ∧
      Nonempty (GroupExtension N E (DihedralGroup 7)) := by
  obtain ⟨N, hN, ⟨S⟩⟩ := extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two
    (p := 7) (a := 12) E hE (by decide) h2
  obtain ⟨r, s, hr, hs, hp, hc⟩ := prime_dihedral_lifts (p := 7) (a := 12) (by decide)
    S.rightHom S.rightHom_surjective hE
  let d : S.DihedralPrimeLifts := ⟨r, s, hr, hs, hp, hc⟩
  exact ⟨N, hN, seven_dihedral_kernel_rank_ge_six S d
    (order1792_rotation_action_ne_one S d h7) (IsPGroup.of_card (n := 11) hN), ⟨S⟩⟩

private def order28672DihedralWeight (r : ℕ) : ℕ :=
  7 ^ (r / 3) * 2048 ^ (r - 4) * 256

private theorem order28672_fixed_kernel_le (N : FiniteGrp.{0}) (hN : Nat.card N = 2048) :
    gWith (fun E => ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))) 28672 ≤
      order28672DihedralWeight (Group.rank N) := by
  let T : Sylow 7 (MulAut N) := default
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 11) hN
  have hr := rank_le_of_card_two_pow N (a := 11) hN
  have hT := seven_sylow_card_le_of_rank_le_twelve hp T (by omega)
  exact seven_dihedral_orbit_fiber_le N (a := 11) hN rfl T hT

/-- Count the mixed Sylow family over the six possible kernel ranks. -/
theorem gWith_order28672_mixed_le :
    gWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 28672 ≤ 179728584390861965573113466592646202916864 := by
  let P (N E : FiniteGrp.{0}) := ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))
  let Q (i : Fin 6) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 2048 ∧ Group.rank N = 6 + i.val ∧ P N E
  let caps (i : Fin 6) := order2048RankCap (6 + i.val)
  have hK (i : Fin 6) : gWith (fun N => Group.rank N = 6 + i.val) 2048 ≤ caps i :=
    order2048_rank_le _ (by omega)
  have hQ (i : Fin 6) : gWith (Q i) 28672 ≤
      caps i * order28672DihedralWeight (6 + i.val) := by
    refine (gWith_by_restricted_kernel_le (fun N => Group.rank N = 6 + i.val) P 2048 28672
      (order28672DihedralWeight (6 + i.val)) ?_ ?_).trans (Nat.mul_le_mul_right _ (hK i))
    · rintro _ _ _ e ⟨h7, ⟨S⟩⟩
      exact ⟨h7, ⟨changeKernel e S⟩⟩
    · intro N hN hr
      rw [← hr]
      exact order28672_fixed_kernel_le N hN
  calc
    _ ≤ ∑ i, gWith (Q i) 28672 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E hE ⟨h2, h7⟩
      obtain ⟨N, hN, hlo, hS⟩ := order28672_mixed_dihedral_extension E hE h2 h7
      have hup := rank_le_of_card_two_pow N (a := 11) hN
      exact ⟨⟨Group.rank N - 6, by omega⟩, N, hN, by dsimp; omega, h7, hS⟩
    _ ≤ ∑ i, caps i * order28672DihedralWeight (6 + i.val) := sum_le_sum fun i _ => hQ i
    _ = _ := by decide +kernel

/-- Count all order-28672 groups by their normal Sylow and mixed families. -/
theorem order28672_count_le : g 28672 ≤ 184183924152951793355826563792663023190016 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 7, HasNormalSylowTwo, fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 28672) (P := fun _ => True) (by
    intro E _ _
    by_cases h7 : HasNormalPrime 7 E
    · exact ⟨0, h7⟩
    by_cases h2 : HasNormalSylowTwo E
    · exact ⟨1, h2⟩
    · exact ⟨2, h2, h7⟩)
  have hsum : g 28672 ≤ gWith (HasNormalPrime 7) 28672 +
      (gWith HasNormalSylowTwo 28672 + gWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 28672) := by
    simpa only [F, g, gWith, and_true, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one] using h
  have ht := two_mul_g_two_pow_le_g_three_mul_two_pow (a := 12) (by decide)
  change 2 * g 4096 ≤ g 12288 at ht
  have hC := order12288_count_le
  have h7 := normal_prime_classes_le 7 4096 (by decide)
  change gWith (HasNormalPrime 7) 28672 ≤ 4096 * g 4096 at h7
  have h2 := normal_sylow_two_28672_le
  have hm := gWith_order28672_mixed_le
  omega

/-- This order fits the uniform cap in the exponent-fifteen sieve. -/
theorem order28672_count_le_two_pow_138 : g 28672 ≤ 2 ^ 138 :=
  order28672_count_le.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.order28672_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order28672_count_le

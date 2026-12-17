module

public import Erdos1160.OrderOneHundredNinetyTwoSylow
import all Erdos1160.OrderOneHundredNinetyTwoSylow

/-!
# Two nonnormal Sylow subgroups at order 1536

When both Sylow subgroups are nonnormal, either the Sylow three action gives
an (S_4) quotient or the Sylow two-core has a dihedral quotient with
one of three possible rotation fixed subgroup orders.
-/

@[expose] public section

open CategoryTheory Equiv GroupExtension

namespace Erdos1160

/-- The dihedral extension uses the normal core itself with its subgroup inclusion. -/
theorem odd_part_three_normal_core_rotation_fixed (G : FiniteGrp.{0}) (a : ℕ)
    (hG : Nat.card G = 3 * 2 ^ a) (P : Sylow 2 G) (hP : ¬ P.toSubgroup.Normal) :
    Nat.card P.normalCore = 2 ^ (a - 1) ∧
      ∃ S : GroupExtension P.normalCore G (DihedralGroup 3), S.inl = P.normalCore.subtype ∧
        ∃ d : S.DihedralLifts, Nat.card (Sylow 3 G) *
          Nat.card {x : P.normalCore // S.conjAct d.rotation x = x} = 2 ^ (a - 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ha, hk, ⟨e⟩⟩ := odd_part_three_quotient_of_nonnormal_sylow_two P hG hP
  obtain ⟨e'⟩ := threePointPermMulEquivDihedral
  let K := P.normalCore
  let S := extensionOfQuotient K (e.trans e')
  obtain ⟨r, s, hr, hs, hr3, hsr⟩ :=
    odd_part_three_dihedral_lifts S.rightHom S.rightHom_surjective hG
  let d : S.DihedralLifts := ⟨r, s, hr, hs, hr3, hsr⟩
  let R := Subgroup.zpowers r
  have hRcard : Nat.card R = 3 := d.card_zpowers_rotation
  have hRindex : R.index = 2 ^ a := by
    have h := R.index_mul_card
    rw [hRcard, hG] at h
    omega
  have hRpg : IsPGroup 3 R := IsPGroup.of_card (n := 1) hRcard
  let T : Sylow 3 G := hRpg.toSylow (by
    rw [hRindex]
    exact fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))
  let H := Subgroup.normalizer (R : Set G)
  have hrH : r ∈ H := Subgroup.le_normalizer (Subgroup.mem_zpowers _)
  have hsH : s ∈ H := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change R.map (MulAut.conj s).toMonoidHom = R
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (s * r * s⁻¹) = R
    rw [hsr, Subgroup.zpowers_inv]
  have hsect (q : DihedralGroup 3) : d.toSection q ∈ H := by
    cases q with
    | r i => exact H.pow_mem hrH i.val
    | sr i => exact H.mul_mem hsH (H.pow_mem hrH i.val)
  let p := S.rightHom.comp H.subtype
  have hp : Function.Surjective p := fun q => ⟨⟨d.toSection q, hsect q⟩,
    d.toSection.rightInverse_rightHom q⟩
  have hHcard := Subgroup.card_ker_mul_card_range p
  rw [MonoidHom.range_eq_top.mpr hp, Subgroup.card_top, DihedralGroup.nat_card] at hHcard
  have hHindex : H.index = Nat.card (Sylow 3 G) := T.card_eq_index_normalizer.symm
  have hprod := H.index_mul_card
  have hfix : Nat.card {x : K // S.conjAct d.rotation x = x} = Nat.card p.ker :=
    card_rotation_fixed_eq_normalizer_kernel d
  have hpow : 2 ^ a = 2 ^ (a - 1) * 2 := by
    rw [← pow_succ, show a - 1 + 1 = a by omega]
  rw [hHindex, ← hHcard, ← hfix, ← Nat.mul_assoc, hG, hpow] at hprod
  refine ⟨hk, S, rfl, d, ?_⟩
  change Nat.card (Sylow 3 G) * Nat.card {x : K // S.conjAct d.rotation x = x} = 2 ^ (a - 1)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 6 by decide)
  calc
    _ = 3 * (2 ^ (a - 1) * 2) := hprod
    _ = 2 ^ (a - 1) * 6 := by ring

/-- In a dihedral presentation obtained from a nonnormal Sylow two-subgroup,
the Sylow three count times the rotation fixed subgroup order is the kernel order. -/
theorem odd_part_three_nonnormal_two_rotation_fixed (G : FiniteGrp.{0}) (a : ℕ)
    (hG : Nat.card G = 3 * 2 ^ a) (h2 : ¬ HasNormalSylowTwo G) :
    ∃ K : FiniteGrp.{0}, Nat.card K = 2 ^ (a - 1) ∧
      ∃ S : GroupExtension K G (DihedralGroup 3), ∃ d : S.DihedralLifts,
        Nat.card (Sylow 3 G) * Nat.card {x : K // S.conjAct d.rotation x = x} = 2 ^ (a - 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  obtain ⟨hk, S, _, d, hprod⟩ := odd_part_three_normal_core_rotation_fixed G a hG P (fun h => h2 ⟨P, h⟩)
  exact ⟨FiniteGrp.of P.normalCore, hk, S, d, hprod⟩

/-- The nonnormal order-1536 cases reduce to a symmetric quotient of order
twenty-four or a dihedral quotient whose rotation fixes one, four, or
sixteen elements of the Sylow two-core. -/
theorem order1536_mixed_sylow_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 1536)
    (h2 : ¬ HasNormalSylowTwo G) (h3 : ¬ HasNormalThree G) :
    (∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 64) ∨
      ∃ K : FiniteGrp.{0}, Nat.card K = 256 ∧
        ∃ S : GroupExtension K G (DihedralGroup 3), ∃ d : S.DihedralLifts,
          let c := Nat.card {x : K // S.conjAct d.rotation x = x}
          c = 1 ∨ c = 4 ∨ c = 16 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hG' : Nat.card G = 3 * 2 ^ 9 := hG
  obtain ⟨K, hk, S, d, hprod⟩ := odd_part_three_nonnormal_two_rotation_fixed G 9 hG' h2
  change Nat.card K = 256 at hk
  change Nat.card (Sylow 3 G) * Nat.card {x : K // S.conjAct d.rotation x = x} = 256 at hprod
  have hdiv : Nat.card (Sylow 3 G) ∣ 2 ^ 8 := ⟨_, hprod.symm⟩
  obtain ⟨j, hj, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hmod := card_sylow_modEq_one (p := 3) (G := G)
  change Nat.card (Sylow 3 G) % 3 = 1 at hmod
  have hn : j ≠ 0 := by
    intro hj0
    rw [hj0, pow_zero] at hcard
    let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp hcard.le
    let T : Sylow 3 G := default
    have hT := (sylow_card_index_of_card_eq_two_pow_mul_prime T (by decide) (hG'.trans (mul_comm _ _))).1
    exact h3 ⟨T, T.normal_of_subsingleton, hT⟩
  have hcases : Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 16 ∨
      Nat.card (Sylow 3 G) = 64 ∨ Nat.card (Sylow 3 G) = 256 := by
    rw [hcard] at hmod ⊢
    interval_cases j
    · exact (hn rfl).elim
    · norm_num at hmod
    · decide
    · norm_num at hmod
    · decide
    · norm_num at hmod
    · decide
    · norm_num at hmod
    · decide
  rcases hcases with hc | hc | hc | hc
  · rcases odd_part_three_of_four_sylows hG' hc with ⟨N, hN, hNcard⟩ | ⟨f, hf, hker⟩
    · have hpow : Nat.card N = 2 ^ (Nat.card G).factorization 2 := by
        rw [hNcard, hG]
        decide +kernel
      exact (h2 ⟨Sylow.ofCard N hpow, hN⟩).elim
    · exact Or.inl ⟨f, hf, by omega⟩
  · exact Or.inr ⟨K, hk, S, d, Or.inr (Or.inr (by rw [hc] at hprod; omega))⟩
  · exact Or.inr ⟨K, hk, S, d, Or.inr (Or.inl (by rw [hc] at hprod; omega))⟩
  · exact Or.inr ⟨K, hk, S, d, Or.inl (by rw [hc] at hprod; omega)⟩

end Erdos1160

/-- info: 'Erdos1160.order1536_mixed_sylow_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_mixed_sylow_cases

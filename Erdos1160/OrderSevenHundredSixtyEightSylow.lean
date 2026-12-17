module

public import Erdos1160.OrderOneHundredNinetyTwoSylow
import all Erdos1160.OrderOneHundredNinetyTwoSylow

/-!
# Two nonnormal Sylow subgroups at order 768

The Sylow-three count distinguishes the symmetric quotient from the
dihedral quotients whose rotation has a small fixed subgroup.
-/

@[expose] public section

open CategoryTheory Equiv GroupExtension

namespace Erdos1160

/-- Both nonnormal Sylow subgroups at order 768 give a symmetric quotient
with kernel of order thirty-two, or a dihedral quotient whose lifted rotation
fixes at most eight elements of its kernel. -/
theorem order_seven_hundred_sixty_eight_mixed_core_cases (G : FiniteGrp.{0})
    (hG : Nat.card G = 768) (h2 : ¬ HasNormalSylowTwo G) (h3 : ¬ HasNormalPrime 3 G) :
    (∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 32) ∨
      ∃ K : FiniteGrp.{0}, Nat.card K = 128 ∧
        ∃ S : GroupExtension K G (DihedralGroup 3), ∃ d : S.DihedralLifts,
          Nat.card {x : K // S.conjAct d.rotation x = x} ≤ 8 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 2 G := default
  have hG' : Nat.card G = 3 * 2 ^ 8 := hG
  obtain ⟨_, hK, ⟨e⟩⟩ := odd_part_three_quotient_of_nonnormal_sylow_two P hG'
    (fun h => h2 ⟨P, h⟩)
  obtain ⟨e'⟩ := threePointPermMulEquivDihedral
  let K := P.normalCore
  let S := extensionOfQuotient K (e.trans e')
  obtain ⟨r, s, hr, hs, hr3, hsr⟩ :=
    odd_part_three_dihedral_lifts S.rightHom S.rightHom_surjective hG'
  let d : S.DihedralLifts := ⟨r, s, hr, hs, hr3, hsr⟩
  let R := Subgroup.zpowers r
  have hRcard : Nat.card R = 3 := d.card_zpowers_rotation
  have hRindex : R.index = 256 := by
    have h := R.index_mul_card
    rw [hRcard, hG] at h
    omega
  have hRpg : IsPGroup 3 R := IsPGroup.of_card (n := 1) hRcard
  let T : Sylow 3 G := hRpg.toSylow (by rw [hRindex]; decide)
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
  rw [hHindex, ← hHcard, hG] at hprod
  have hcount : Nat.card (Sylow 3 G) = 4 ∨ 16 ≤ Nat.card (Sylow 3 G) := by
    have hdiv : Nat.card (Sylow 3 G) ∣ 2 ^ 8 := by
      simpa only [show (T : Subgroup G).index = 256 from hRindex, Nat.reducePow] using T.card_dvd_index
    obtain ⟨j, hj, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    have hmod := card_sylow_modEq_one (p := 3) (G := G)
    change Nat.card (Sylow 3 G) % 3 = 1 at hmod
    rw [hcard] at hmod hprod
    have hn : j ≠ 0 := by
      intro hj0
      rw [hj0, pow_zero] at hcard
      let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp hcard.le
      exact h3 ⟨T, T.normal_of_subsingleton, hRcard⟩
    interval_cases j
    · exact (hn rfl).elim
    · norm_num at hmod
    · exact Or.inl hcard
    · norm_num at hmod
    · rw [hcard]
      exact Or.inr (by decide)
    · norm_num at hmod
    · rw [hcard]
      exact Or.inr (by decide)
    · norm_num at hmod
    · rw [hcard]
      exact Or.inr (by decide)
  rcases hcount with hc | hc
  · rcases odd_part_three_of_four_sylows hG' hc with ⟨N, hN, hNcard⟩ | ⟨f, hf, hk⟩
    · have hpow : Nat.card N = 2 ^ (Nat.card G).factorization 2 := by
        rw [hNcard, hG]
        decide +kernel
      exact (h2 ⟨Sylow.ofCard N hpow, hN⟩).elim
    · exact Or.inl ⟨f, hf, by omega⟩
  · have hfix := card_rotation_fixed_eq_normalizer_kernel d
    have hker : Nat.card p.ker ≤ 8 := by
      by_contra! hlarge
      have hmul := Nat.mul_le_mul (show 9 ≤ Nat.card p.ker by omega) hc
      have htotal : Nat.card p.ker * Nat.card (Sylow 3 G) * 6 = 768 := by
        convert hprod using 1
        ring
      omega
    exact Or.inr ⟨FiniteGrp.of K, hK, S, d, hfix.le.trans hker⟩

/-- info: 'Erdos1160.order_seven_hundred_sixty_eight_mixed_core_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_seven_hundred_sixty_eight_mixed_core_cases

end Erdos1160

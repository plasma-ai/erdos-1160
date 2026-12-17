module

public import Erdos1160.DihedralRotationNormal
public import Erdos1160.DihedralThreeLifts
public import Erdos1160.FourSylowThree
public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.ThreePointDihedral

/-!
# Two nonnormal Sylow subgroups at order 192

The Sylow three normalizer maps onto the dihedral quotient of order six.
Its kernel is the fixed subgroup of the lifted rotation, which determines
the two possible nontrivial Sylow three counts.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory Equiv GroupExtension

private theorem card_rotation_fixed_eq_normalizer_kernel
    {K G : Type*} [Group K] [Finite K] [Group G] [Finite G]
    {S : GroupExtension K G (DihedralGroup 3)} (d : S.DihedralLifts) :
    Nat.card {x : K // S.conjAct d.rotation x = x} =
      Nat.card (S.rightHom.comp
        (Subgroup.normalizer (Subgroup.zpowers d.rotation : Set G)).subtype).ker := by
  let R := Subgroup.zpowers d.rotation
  let H := Subgroup.normalizer (R : Set G)
  let p := S.rightHom.comp H.subtype
  have hmem (x : K) (hx : S.conjAct d.rotation x = x) : S.inl x ∈ H := by
    have hcomm : d.rotation * S.inl x = S.inl x * d.rotation := by
      have h := S.inl_conjAct_comm (e := d.rotation) (n := x)
      rw [hx] at h
      exact mul_inv_eq_iff_eq_mul.mp h.symm
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change R.map (MulAut.conj (S.inl x)).toMonoidHom = R
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (S.inl x * d.rotation * (S.inl x)⁻¹) = R
    rw [← hcomm, mul_inv_cancel_right]
  let f (x : {x : K // S.conjAct d.rotation x = x}) : p.ker :=
    ⟨⟨S.inl x, hmem x x.property⟩, MonoidHom.mem_ker.mpr (S.rightHom_inl x)⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro x y h
    exact Subtype.ext (S.inl_injective (congrArg (fun z : p.ker => (z.val : G)) h))
  · intro y
    have hy : (y.val : G) ∈ S.rightHom.ker := MonoidHom.mem_ker.mpr
      (MonoidHom.mem_ker.mp y.property)
    obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hy)
    have hxH : S.inl x ∈ H := hx.symm ▸ y.val.property
    have hxR : S.inl x * d.rotation * (S.inl x)⁻¹ ∈ R :=
      (Subgroup.mem_normalizer_iff.mp hxH d.rotation).mp (Subgroup.mem_zpowers _)
    have hc : S.inl x * d.rotation * (S.inl x)⁻¹ = d.rotation :=
      d.rightHom_injOn_zpowers_rotation hxR (Subgroup.mem_zpowers _) (by simp)
    have hcomm : S.inl x * d.rotation = d.rotation * S.inl x :=
      mul_inv_eq_iff_eq_mul.mp hc
    have hfix : S.conjAct d.rotation x = x := by
      apply S.inl_injective
      rw [S.inl_conjAct_comm, ← hcomm, mul_inv_cancel_right]
    exact ⟨⟨x, hfix⟩, Subtype.ext (Subtype.ext hx)⟩

/-- Both nonnormal Sylow subgroups at order 192 give a symmetric quotient
with kernel of order eight, or a dihedral quotient with rotation fixed
subgroup of order two in the kernel. -/
theorem order_one_hundred_ninety_two_mixed_core_cases (G : FiniteGrp.{0})
    (hG : Nat.card G = 192) (h2 : ¬ HasNormalSylowTwo G) (h3 : ¬ HasNormalPrime 3 G) :
    (∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 8) ∨
      ∃ K : FiniteGrp.{0}, Nat.card K = 32 ∧
        ∃ S : GroupExtension K G (DihedralGroup 3), ∃ d : S.DihedralLifts,
          Nat.card {x : K // S.conjAct d.rotation x = x} = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 2 G := default
  have hG' : Nat.card G = 3 * 2 ^ 6 := hG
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
  have hRindex : R.index = 64 := by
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
  have hcount : Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 16 := by
    have hdiv : Nat.card (Sylow 3 G) ∣ 2 ^ 6 := by
      simpa only [show (T : Subgroup G).index = 64 from hRindex, Nat.reducePow] using T.card_dvd_index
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
    · exact Or.inr hcard
    · norm_num at hmod
    · norm_num at hprod
      omega
  rcases hcount with hc | hc
  · rcases odd_part_three_of_four_sylows hG' hc with ⟨N, hN, hNcard⟩ | ⟨f, hf, hk⟩
    · have hpow : Nat.card N = 2 ^ (Nat.card G).factorization 2 := by
        rw [hNcard, hG]
        decide +kernel
      exact (h2 ⟨Sylow.ofCard N hpow, hN⟩).elim
    · exact Or.inl ⟨f, hf, by omega⟩
  · have hfix := card_rotation_fixed_eq_normalizer_kernel d
    have hker : Nat.card p.ker = 2 := by rw [hc] at hprod; omega
    exact Or.inr ⟨FiniteGrp.of K, hK, S, d, hfix.trans hker⟩

/--
info: 'Erdos1160.order_one_hundred_ninety_two_mixed_core_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_one_hundred_ninety_two_mixed_core_cases

end Erdos1160

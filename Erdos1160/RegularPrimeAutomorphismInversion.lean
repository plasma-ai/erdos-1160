module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup

/-!
# Inversion of prime-order automorphisms on groups of the next order

A prime-order automorphism acts regularly on the nonidentity elements
when the group has one more element than the automorphism's order.
If the group has even order, a putative inverter has a fixed subgroup
of order at most two, but the image of its norm map lies in that subgroup.
-/

@[expose] public section

open MulAction

namespace Erdos1160

variable {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]

private theorem prime_automorphism_regular (hK : Nat.card K = p + 1)
    {τ : MulAut K} (hτ : orderOf τ = p) (x : K) (hx : x ≠ 1) :
    stabilizer (Subgroup.zpowers τ) x = ⊥ ∧
      orbit (Subgroup.zpowers τ) x = ({1} : Set K)ᶜ := by
  let A := Subgroup.zpowers τ
  let F := FixedPoints.subgroup A K
  have hA : Nat.card A = p := (Nat.card_zpowers τ).trans hτ
  let : Fact (Nat.card A).Prime := ⟨hA.symm ▸ (Fact.out : p.Prime)⟩
  have hp : IsPGroup p A := IsPGroup.of_card (n := 1) (by simpa using hA)
  have hn : F ≠ ⊤ := by
    intro hf
    have he : τ = 1 := by
      apply MulEquiv.ext
      intro y
      have hy : y ∈ F := by rw [hf]; exact Subgroup.mem_top y
      exact (FixedPoints.mem_subgroup A K y).mp hy ⟨τ, Subgroup.mem_zpowers τ⟩
    exact (Fact.out : p.Prime).ne_one ((by simpa only [he, orderOf_one] using hτ : 1 = p).symm)
  have hlt : Nat.card F < Nat.card K :=
    lt_of_not_ge fun h => hn (F.eq_top_of_le_card h)
  have hmod := hp.card_modEq_card_fixedPoints K
  change Nat.card K % p = Nat.card F % p at hmod
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [hK, Nat.add_mod_left, Nat.mod_eq_of_lt hp] at hmod
  have hF : F = ⊥ := F.eq_bot_of_card_eq (by
    have hle : Nat.card F ≤ p := by omega
    rcases hle.lt_or_eq with hlt | he
    · exact (by simpa only [Nat.mod_eq_of_lt hlt] using hmod : 1 = Nat.card F).symm
    · rw [he, Nat.mod_self] at hmod
      omega)
  have hs : stabilizer A x = ⊥ := by
    apply (stabilizer A x).eq_bot_or_eq_top_of_prime_card.resolve_right
    intro ht
    have hf : x ∈ F := by
      intro a
      apply mem_stabilizer_iff.mp
      rw [ht]
      exact Subgroup.mem_top a
    exact hx (hF ▸ hf : x ∈ (⊥ : Subgroup K))
  refine ⟨hs, Set.eq_of_subset_of_ncard_le ?_ ?_⟩
  · intro y hy
    obtain ⟨a, rfl⟩ := mem_orbit_iff.mp hy
    change (a : MulAut K) x ≠ 1
    exact fun e => hx ((a : MulAut K).injective (e.trans (map_one _).symm))
  · rw [Set.ncard_compl, Set.ncard_singleton, hK, ← index_stabilizer, hs,
      Subgroup.index_bot, hA]
    omega

private theorem order_dvd_two_of_prime_automorphism (hK : Nat.card K = p + 1)
    (hEven : 2 ∣ Nat.card K)
    {τ : MulAut K} (hτ : orderOf τ = p) (x : K) : orderOf x ∣ 2 := by
  by_cases hx : x = 1
  · simp [hx]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 hEven
  have hyne : y ≠ 1 := by intro h; simp [h] at hy
  have hyorbit : y ∈ orbit (Subgroup.zpowers τ) x := by
    rw [(prime_automorphism_regular hK hτ x hx).2]
    exact hyne
  obtain ⟨a, rfl⟩ := mem_orbit_iff.mp hyorbit
  have hxe : orderOf x = 2 := ((a : MulAut K).orderOf_eq x).symm.trans hy
  exact hxe ▸ dvd_rfl

/-- A regular prime-order action on the nonidentity elements of an even-order group forces it to be abelian. -/
theorem isMulCommutative_of_regular_prime_automorphism (hK : Nat.card K = p + 1)
    (hEven : 2 ∣ Nat.card K)
    {τ : MulAut K} (hτ : orderOf τ = p) : IsMulCommutative K :=
  ⟨⟨fun x y => Commute.of_orderOf_dvd_two (order_dvd_two_of_prime_automorphism hK hEven hτ) x y⟩⟩

private theorem regular_prime_inverter_involutive
    (hK : Nat.card K = p + 1) {τ σ : MulAut K} (hτ : orderOf τ = p)
    (hconj : MulAut.conj σ τ = τ⁻¹) : σ ^ 2 = 1 := by
  apply MulEquiv.ext
  intro x
  change σ (σ x) = x
  by_cases hx : x = 1
  · simp [hx]
  have hσx : σ x ≠ 1 := fun h => hx (σ.injective (h.trans (map_one σ).symm))
  have horbit := (prime_automorphism_regular hK hτ x hx).2
  obtain ⟨a, ha⟩ := mem_orbit_iff.mp (show σ x ∈ orbit (Subgroup.zpowers τ) x from
    horbit.symm ▸ hσx)
  change (a : MulAut K) x = σ x at ha
  have hca : MulAut.conj σ (a : MulAut K) = (a : MulAut K)⁻¹ := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp a.property
    rw [← hm, map_zpow, hconj, inv_zpow]
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hca
  calc
    σ (σ x) = (σ * (a : MulAut K)) x := by rw [MulAut.mul_apply, ha]
    _ = ((a : MulAut K)⁻¹ * σ) x := by rw [hca]
    _ = x := by rw [MulAut.mul_apply, ← ha, MulAut.inv_apply_self]

/-- An automorphism cannot invert a prime-order automorphism acting regularly
on the nonidentity elements of an even-order group with more than four elements. -/
theorem no_regular_prime_automorphism_inversion (hK : Nat.card K = p + 1)
    (hEven : 2 ∣ Nat.card K) (hp : 3 < p)
    {τ σ : MulAut K} (hτ : orderOf τ = p)
    (hconj : MulAut.conj σ τ = τ⁻¹) : False := by
  let A := Subgroup.zpowers τ
  have hA : Nat.card A = p := (Nat.card_zpowers τ).trans hτ
  have hsquare (x : K) : x ^ 2 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (order_dvd_two_of_prime_automorphism hK hEven hτ x)
  have hcomm := (isMulCommutative_of_regular_prime_automorphism hK hEven hτ).is_comm.comm
  have hσ := regular_prime_inverter_involutive hK hτ hconj
  have hinvol (x : K) : σ (σ x) = x := by
    rw [← MulAut.mul_apply, ← pow_two, hσ, MulAut.one_apply]
  have hfix (x y : K) (hx : x ≠ 1) (hy : y ≠ 1)
      (hfx : σ x = x) (hfy : σ y = y) : x = y := by
    obtain ⟨hs, horbit⟩ := prime_automorphism_regular hK hτ x hx
    obtain ⟨a, ha⟩ := mem_orbit_iff.mp (show y ∈ orbit A x from horbit.symm ▸ hy)
    have haconjugate : MulAut.conj σ (a : MulAut K) = (a : MulAut K)⁻¹ := by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp a.property
      rw [← hm, map_zpow, hconj, inv_zpow]
    have hacomm : σ * (a : MulAut K) = (a : MulAut K)⁻¹ * σ := calc
      _ = (σ * (a : MulAut K) * σ⁻¹) * σ := by simp [mul_assoc]
      _ = _ := by rw [← MulAut.conj_apply, haconjugate]
    have hinv : ((a : MulAut K)⁻¹) x = (a : MulAut K) x := calc
      _ = ((a : MulAut K)⁻¹ * σ) x := by rw [MulAut.mul_apply, hfx]
      _ = (σ * (a : MulAut K)) x := by rw [hacomm]
      _ = _ := by rw [MulAut.mul_apply, show (a : MulAut K) x = y from ha, hfy]
    change stabilizer A x = ⊥ at hs
    have hasquare : a ^ 2 = 1 := by
      have hmem : a ^ 2 ∈ stabilizer A x := by
        apply mem_stabilizer_iff.mpr
        change ((a : MulAut K) ^ 2) x = x
        rw [pow_two, MulAut.mul_apply, ← hinv, MulAut.apply_inv_self]
      simpa only [hs, Subgroup.mem_bot] using hmem
    have hdiv := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hasquare) (hA ▸ orderOf_dvd_natCard a)
    have hcop : Nat.Coprime 2 p :=
      Nat.coprime_two_left.mpr ((Fact.out : p.Prime).odd_of_ne_two (by omega))
    have haone : a = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ hdiv))
    simpa only [haone, one_smul] using ha
  let f : K →* K := {
    toFun x := σ x * x
    map_one' := by simp
    map_mul' x y := by
      rw [map_mul]
      calc
        _ = σ x * ((σ y * x) * y) := by simp only [mul_assoc]
        _ = σ x * ((x * σ y) * y) := by rw [hcomm (σ y) x]
        _ = _ := by simp only [mul_assoc] }
  have hker (x : K) : x ∈ f.ker ↔ σ x = x := by
    change σ x * x = 1 ↔ σ x = x
    rw [← hsquare x, pow_two, mul_left_inj]
  have hss : Subsingleton {x : f.ker // x ≠ 1} := by
    refine ⟨fun x y => Subtype.ext (Subtype.ext ?_)⟩
    exact hfix x.val.val y.val.val (fun h => x.property (Subtype.ext h))
      (fun h => y.property (Subtype.ext h)) ((hker _).mp x.val.property)
      ((hker _).mp y.val.property)
  have hker_le : Nat.card f.ker ≤ 2 := by
    have hc := Set.ncard_add_ncard_compl ({1} : Set f.ker)
    rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at hc
    have h := Finite.card_le_one_iff_subsingleton.mpr hss
    change 1 + Nat.card {x : f.ker // x ≠ 1} = Nat.card f.ker at hc
    omega
  have hrange : f.range ≤ f.ker := by
    rintro _ ⟨x, rfl⟩
    apply (hker _).mpr
    change σ (σ x * x) = σ x * x
    rw [map_mul, hinvol, hcomm x (σ x)]
  have hrange_le : Nat.card f.range ≤ Nat.card f.ker :=
    Nat.card_le_card_of_injective (Subgroup.inclusion hrange) (Subgroup.inclusion_injective _)
  have hproduct := Subgroup.card_ker_mul_card_range f
  rw [hK] at hproduct
  have hle := Nat.mul_le_mul hker_le (hrange_le.trans hker_le)
  omega

/-- info: 'Erdos1160.no_regular_prime_automorphism_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_regular_prime_automorphism_inversion

end Erdos1160

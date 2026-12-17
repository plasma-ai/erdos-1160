module

public import Erdos1160.NormalPrime
public import Erdos1160.OrderThirtySix
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Transfer

/-!
# Groups of order two hundred fifty-two

If the Sylow seven subgroup is self-normalizing, Burnside transfer gives a
normal complement of order 36. The action on its Sylow two subgroups has a
fixed point. The fixed subgroup of the complement must then be the whole
complement, so the Sylow seven subgroup is normal.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos1160

private theorem order_thirty_six_centralizes_seven {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (P K : Subgroup G) [K.Normal]
    (hP : IsPGroup 7 P) (hK : Nat.card K = 36) : K ≤ Subgroup.centralizer (P : Set G) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let act : P →* MulAut K := MulAut.conjNormal.comp P.subtype
  let : MulDistribMulAction P K := MulDistribMulAction.compHom K act
  have hsmul (p : P) (k : K) : ((p • k : K) : G) = (p : G) * k * (p : G)⁻¹ :=
    MulAut.conjNormal_apply (p : G) k
  let F := (Subgroup.centralizer (P : Set G)).comap K.subtype
  have hfixed : (F : Set K) = MulAction.fixedPoints P K := by
    ext k
    rw [MulAction.mem_fixedPoints]
    change (k : G) ∈ Subgroup.centralizer (P : Set G) ↔ _
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro hk p
      apply Subtype.ext
      rw [hsmul, hk p p.property, mul_assoc, mul_inv_cancel, mul_one]
    · intro hk p hp
      have h := congrArg (fun t : K => (t : G)) (hk ⟨p, hp⟩)
      exact mul_inv_eq_iff_eq_mul.mp ((hsmul ⟨p, hp⟩ k).symm.trans h)
  have hSinfo (S : Sylow 2 K) : Nat.card S = 4 ∧ S.index = 9 :=
    sylow_card_index_of_card_eq_prime_pow_mul (a := 2) (k := 9) S hK (by decide)
  let R : Sylow 2 K := Classical.choice inferInstance
  have hnd : ¬ 7 ∣ Nat.card (Sylow 2 K) := by
    intro hd
    have hdiv : Nat.card (Sylow 2 K) ∣ 9 := (hSinfo R).2 ▸ R.card_dvd_index
    exact (by decide : ¬ 7 ∣ 9) (hd.trans hdiv)
  obtain ⟨S, hS⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 2 K) hnd
  have hstable (p : P) (x : K) (hx : x ∈ (S : Subgroup K)) : p • x ∈ (S : Subgroup K) := by
    rw [← MulAction.mem_fixedPoints.mp hS p, Sylow.pointwise_smul_def]
    exact Subgroup.smul_mem_pointwise_smul x p S hx
  have hSF : (S : Subgroup K) ≤ F := by
    intro x hx
    change x ∈ (F : Set K)
    rw [hfixed]
    let f : MulAction.orbit P x → S := fun y =>
      ⟨y.1, by
        obtain ⟨p, hp⟩ := MulAction.mem_orbit_iff.mp y.property
        exact hp ▸ hstable p x hx⟩
    have hf : Function.Injective f := fun _ _ h =>
      Subtype.ext (congrArg (fun y : S => (y : K)) h)
    have hle : Nat.card (MulAction.orbit P x) ≤ 4 :=
      (Nat.card_le_card_of_injective f hf).trans_eq (hSinfo S).1
    obtain ⟨j, hj⟩ := hP.card_orbit x
    have hjzero : j = 0 := by
      by_contra hn
      have hpow : 7 ^ 1 ≤ 7 ^ j :=
        Nat.pow_le_pow_right (by decide) (Nat.one_le_iff_ne_zero.mpr hn)
      rw [hj] at hle
      omega
    let : Fintype (MulAction.orbit P x) := Fintype.ofFinite _
    exact MulAction.mem_fixedPoints_iff_card_orbit_eq_one.mpr
      (by rw [← Nat.card_eq_fintype_card, hj, hjzero, pow_zero])
  have hFlo : 4 ≤ Nat.card F := (hSinfo S).1 ▸
    Nat.card_le_card_of_injective (Subgroup.inclusion hSF) (Subgroup.inclusion_injective hSF)
  have hFdiv : Nat.card F ∣ 36 := hK ▸ F.card_subgroup_dvd_card
  have hFmod : 36 ≡ Nat.card F [MOD 7] := by
    have h := hP.card_modEq_card_fixedPoints K
    rwa [← hfixed, hK] at h
  have hFcert : ∀ d : Fin 37, 4 ≤ (d : ℕ) → (d : ℕ) ∣ 36 →
      36 ≡ (d : ℕ) [MOD 7] → (d : ℕ) = 36 := by
    decide +kernel
  have hFhi := Nat.le_of_dvd (by decide : 0 < 36) hFdiv
  have hFcard : Nat.card F = 36 := hFcert ⟨Nat.card F, Nat.lt_succ_of_le hFhi⟩ hFlo hFdiv hFmod
  have hFtop : F = ⊤ := F.eq_top_of_card_eq (hFcard.trans hK.symm)
  intro k hk
  exact show (⟨k, hk⟩ : K) ∈ F from hFtop ▸ Subgroup.mem_top _

/-- Every group of order 252 has a normal subgroup of order seven. -/
theorem exists_normal_seven_of_card_two_hundred_fifty_two {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 252) : ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 7 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := Classical.choice inferInstance
  have hPdata : Nat.card P = 7 ∧ P.index = 36 := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul
      (a := 1) (k := 36) P hG (by decide)
  have hdiv : Nat.card (Sylow 7 G) ∣ 36 := hPdata.2 ▸ P.card_dvd_index
  have hcert : ∀ d : Fin 37, (d : ℕ) ∣ 36 → (d : ℕ) ≡ 1 [MOD 7] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 36 := by
    decide +kernel
  have hhi := Nat.le_of_dvd (by decide : 0 < 36) hdiv
  have hcounts : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 36 :=
    hcert ⟨_, Nat.lt_succ_of_le hhi⟩ hdiv (card_sylow_modEq_one 7 G)
  rcases hcounts with hcount | hcount
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp hcount.le
    exact ⟨P, P.normal_of_subsingleton, hPdata.1⟩
  have hnormalizer : Nat.card (Subgroup.normalizer (P : Set G)) = 7 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hcount, hG] at h
    omega
  have hnormalizer_eq : Subgroup.normalizer (P : Set G) = (P : Subgroup G) :=
    (Subgroup.eq_of_le_of_card_ge P.le_normalizer (hnormalizer.trans hPdata.1.symm).le).symm
  let : IsCyclic P := isCyclic_of_prime_card hPdata.1
  have hcentral : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
    rw [hnormalizer_eq]
    exact Subgroup.le_centralizer (P : Subgroup G)
  let K := (MonoidHom.transferSylow P hcentral).ker
  have hc : K.IsComplement' (P : Subgroup G) := MonoidHom.ker_transferSylow_isComplement' P hcentral
  have hK : Nat.card K = 36 := hc.index_eq_card.symm.trans hPdata.2
  have hKcentral := order_thirty_six_centralizes_seven (P : Subgroup G) K P.isPGroup' hK
  have htop : Subgroup.normalizer (P : Set G) = ⊤ := by
    apply top_unique
    rw [← hc.sup_eq_top]
    exact sup_le (hKcentral.trans (Subgroup.centralizer_le_normalizer _)) P.le_normalizer
  exact ⟨P, Subgroup.normalizer_eq_top_iff.mp htop, hPdata.1⟩

/-- There are at most 1800 isomorphism classes of groups of order 252. -/
theorem g_two_hundred_fifty_two_le : g 252 ≤ 1800 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 252} =
      {G : FiniteGrp.{0} | Nat.card G = 252 ∧ HasNormalPrime 7 G} := by
    ext G
    exact ⟨fun h => ⟨h, exists_normal_seven_of_card_two_hundred_fifty_two h⟩, And.left⟩
  calc
    g 252 = gWith (HasNormalPrime 7) 252 := by
      unfold g gWith
      rw [horders]
    _ ≤ 36 * g 36 := normal_prime_classes_le 7 36 (by decide)
    _ ≤ 1800 := Nat.mul_le_mul_left 36 g_thirty_six_le_fifty

/-- info: 'Erdos1160.g_two_hundred_fifty_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g_two_hundred_fifty_two_le

end Erdos1160

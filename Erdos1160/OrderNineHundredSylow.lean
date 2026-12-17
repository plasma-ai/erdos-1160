module

public import Erdos1160.SylowCore
import Erdos1160.OrderThirty
import Erdos1160.PrimeTimesSmaller
import all Erdos1160.OrderFourHundredThirtyTwoSylow
import Mathlib.GroupTheory.Transfer

/-!
# The Sylow five action at order 900

A self-normalizing Sylow five subgroup gives a transfer complement of
order thirty-six, which centralizes the Sylow subgroup. In the degree-six
action, the kernel has a characteristic subgroup of order five.
-/

@[expose] public section

open Equiv
open scoped Pointwise

namespace Erdos1160

private theorem order36_centralizes_five {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (P K : Subgroup G) [K.Normal]
    (hP : IsPGroup 5 P) (hK : Nat.card K = 36) : K ≤ Subgroup.centralizer (P : Set G) := by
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
  have hnd : ¬ 5 ∣ Nat.card (Sylow 2 K) := by
    intro hd
    have hdiv : Nat.card (Sylow 2 K) ∣ 9 := (hSinfo R).2 ▸ R.card_dvd_index
    exact (by decide : ¬ 5 ∣ 9) (hd.trans hdiv)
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
      have hpow : 5 ^ 1 ≤ 5 ^ j :=
        Nat.pow_le_pow_right (by decide) (Nat.one_le_iff_ne_zero.mpr hn)
      rw [hj] at hle
      omega
    let : Fintype (MulAction.orbit P x) := Fintype.ofFinite _
    exact MulAction.mem_fixedPoints_iff_card_orbit_eq_one.mpr
      (by rw [← Nat.card_eq_fintype_card, hj, hjzero, pow_zero])
  have hFfour : 4 ∣ Nat.card F := (hSinfo S).1 ▸ Subgroup.card_dvd_of_le hSF
  have hFdiv : Nat.card F ∣ 36 := hK ▸ F.card_subgroup_dvd_card
  have hFmod : 36 ≡ Nat.card F [MOD 5] := by
    have h := hP.card_modEq_card_fixedPoints K
    rwa [← hfixed, hK] at h
  have hFcert : ∀ d : Fin 37, 4 ∣ (d : ℕ) → (d : ℕ) ∣ 36 →
      36 ≡ (d : ℕ) [MOD 5] → (d : ℕ) = 36 := by
    decide +kernel
  have hFhi := Nat.le_of_dvd (by decide : 0 < 36) hFdiv
  have hFcard : Nat.card F = 36 := hFcert ⟨Nat.card F, Nat.lt_succ_of_le hFhi⟩ hFfour hFdiv hFmod
  have hFtop : F = ⊤ := F.eq_top_of_card_eq (hFcard.trans hK.symm)
  intro k hk
  exact show (⟨k, hk⟩ : K) ∈ F from hFtop ▸ Subgroup.mem_top _

/-- Every group of order 900 has a normal subgroup of order five or twenty-five. -/
theorem order900_normal_five_or_twenty_five {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 900) :
    (∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5) ∨
      ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 25 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hP (Q : Sylow 5 G) : Nat.card Q = 25 ∧ Q.index = 36 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 36) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 36 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 37, (d : ℕ) ∣ 36 → (d : ℕ) ≡ 1 [MOD 5] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 36 ∨ (d : ℕ) = 6 := by decide +kernel
  have hc : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 36 ∨ Nat.card (Sylow 5 G) = 6 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 5 G)
  rcases hc with h1 | h36 | h6
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact Or.inr ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  · let H := Subgroup.normalizer (P : Set G)
    have hH : Nat.card H = 25 := by
      have h := H.card_mul_index
      rw [show H.index = 36 from P.card_eq_index_normalizer.symm.trans h36, hG] at h
      omega
    have heq : (P : Subgroup G) = H :=
      Subgroup.eq_of_le_of_card_ge P.le_normalizer (hH.trans (hP P).1.symm).le
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP P).1
    have hcentral : H ≤ Subgroup.centralizer (P : Set G) := by
      rw [← heq]
      exact Subgroup.le_centralizer (H := (P : Subgroup G))
    let K := (MonoidHom.transferSylow P hcentral).ker
    have hcomp : K.IsComplement' (P : Subgroup G) :=
      MonoidHom.ker_transferSylow_isComplement' P hcentral
    have hK : Nat.card K = 36 := hcomp.index_eq_card.symm.trans (hP P).2
    have hKcentral := order36_centralizes_five (P : Subgroup G) K P.isPGroup' hK
    have htop : H = ⊤ := top_unique (hcomp.sup_eq_top ▸ sup_le
      (hKcentral.trans (Subgroup.centralizer_le_normalizer _)) P.le_normalizer)
    exact Or.inr ⟨P, Subgroup.normalizer_eq_top_iff.mp htop, (hP P).1⟩
  let f := MulAction.toPermHom G (Sylow 5 G)
  let N := Subgroup.normalizer (P : Set G)
  have hle : f.ker ≤ N := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun x : Perm (Sylow 5 G) => x P) (MonoidHom.mem_ker.mp hg)
  have hN : Nat.card N = 150 := by
    have h := N.card_mul_index
    rw [show N.index = 6 from P.card_eq_index_normalizer.symm.trans h6, hG] at h
    omega
  have hkd : Nat.card f.ker ∣ 150 := hN ▸ Subgroup.card_dvd_of_le hle
  have hk25 : ¬ 25 ∣ Nat.card f.ker :=
    sylow_order_not_dvd_card_action_kernel (a := 2) (fun Q => (hP Q).1) (by rw [h6]; decide)
  have hS : Nat.card (Perm (Sylow 5 G)) = 720 := by
    rw [Nat.card_perm, h6]
    decide
  have hR : Nat.card f.range ∣ 720 := hS ▸ f.range.card_subgroup_dvd_card
  have hcard := Subgroup.card_ker_mul_card_range f
  rw [hG] at hcard
  have htest : ∀ k : Fin 151, (k : ℕ) ∣ 150 → ¬ 25 ∣ (k : ℕ) →
      (900 / (k : ℕ)) ∣ 720 → (k : ℕ) = 5 ∨ (k : ℕ) = 10 ∨ (k : ℕ) = 15 ∨ (k : ℕ) = 30 := by
    decide +kernel
  have hdiv : 900 / Nat.card f.ker = Nat.card f.range := by
    rw [← hcard, Nat.mul_div_cancel_left _ Nat.card_pos]
  have hk : Nat.card f.ker = 5 ∨ Nat.card f.ker = 10 ∨ Nat.card f.ker = 15 ∨ Nat.card f.ker = 30 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hkd)⟩ hkd hk25 (hdiv.symm ▸ hR)
  obtain ⟨T, hTn, hT⟩ : ∃ T : Subgroup f.ker, T.Normal ∧ Nat.card T = 5 := by
    rcases hk with h5 | h10 | h15 | h30
    · exact ⟨⊤, inferInstance, (Subgroup.card_top).trans h5⟩
    · exact exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 2) (by decide) (by decide) h10
    · exact exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 3) (by decide) (by decide) h15
    · exact exists_normal_five_of_card_thirty h30
  have hTcard : Nat.card T = 5 ^ (Nat.card f.ker).factorization 5 := by
    rcases hk with h | h | h | h <;> rw [hT, h] <;> decide +kernel
  let S : Sylow 5 f.ker := Sylow.ofCard T hTcard
  let : T.Characteristic := S.characteristic_of_normal hTn
  exact Or.inl ⟨T.map f.ker.subtype, inferInstance,
    (Subgroup.card_map_of_injective f.ker.subtype_injective).trans hT⟩

end Erdos1160

/-- info: 'Erdos1160.order900_normal_five_or_twenty_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order900_normal_five_or_twenty_five

module

public import Erdos1160.BinaryCoreIndexTwoPullback
public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.NormalPrime
public import Erdos1160.SolvableOddTwentyOneCore

import Mathlib.GroupTheory.IndexNormal

/-!
# Index-two towers for solvable quotients of odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

local instance solvableOddTwentyOneTowerPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- One level retains a characteristic binary kernel and a normal Hall
subgroup of order twenty-one in its quotient. -/
def OddTwentyOneSolvableCoreLayer (r u : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ (K : Subgroup E) (hK : K.Characteristic), letI : K.Characteristic := hK
    Nat.card K = 2 ^ r ∧ Nat.card (E ⧸ K) = 2 ^ u * 21 ∧
      ∃ H : Subgroup (E ⧸ K), H.Normal ∧ Nat.card H = 21

/-- At level zero the quotient is the normal Hall subgroup. Each higher
level is a cyclic extension of order two of the preceding level. -/
def OddTwentyOneSolvableCoreTower (r : ℕ) : ℕ → FiniteGrp.{0} → Prop
  | 0, E => OddTwentyOneSolvableCoreLayer r 0 E
  | u + 1, E => OddTwentyOneSolvableCoreLayer r (u + 1) E ∧
      ∃ L : FiniteGrp.{0}, Nat.card L = 2 ^ (r + u) * 21 ∧
        OddTwentyOneSolvableCoreTower r u L ∧ Nonempty (GroupExtension L E (CyclicPrime 2))

/-- Every tower level records the characteristic binary kernel used for
the automorphism bound on extensions from that level. -/
theorem OddTwentyOneSolvableCoreTower.coreLayer
    {r u : ℕ} {E : FiniteGrp.{0}} (h : OddTwentyOneSolvableCoreTower r u E) :
    OddTwentyOneSolvableCoreLayer r u E := by
  cases u with
  | zero => exact h
  | succ u => exact h.1

private theorem solvableOddTwentyOneCoreLayer_of_quotient
    {E : FiniteGrp.{0}} {Q : Type} [Group Q] [Finite Q] {r u : ℕ}
    (f : E →* Q) (hf : Function.Surjective f) (hker : Nat.card f.ker = 2 ^ r)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥)
    (hQ : Nat.card Q = 2 ^ u * 21) (H : Subgroup Q) [H.Normal] (hH : Nat.card H = 21) :
    OddTwentyOneSolvableCoreLayer r u E := by
  have hKchar := characteristic_ker_of_no_normal_p_subgroup f hf
    (IsPGroup.of_card hker) hcore
  let : f.ker.Characteristic := hKchar
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  let R := H.map e.symm.toMonoidHom
  have hR : R.Normal := (inferInstance : H.Normal).map _ e.symm.surjective
  have hRcard : Nat.card R = 21 :=
    (Subgroup.card_map_of_injective e.symm.injective).trans hH
  exact ⟨f.ker, hKchar, hker, (Nat.card_congr e.toEquiv).trans hQ, R, hR, hRcard⟩

private theorem exists_indexTwo_over_hall_oddTwentyOne
    {Q : Type} [Group Q] [Finite Q] {u : ℕ} (hQ : Nat.card Q = 2 ^ (u + 1) * 21)
    (H : Subgroup Q) [H.Normal] (hH : Nat.card H = 21) :
    ∃ Q₀ : Subgroup Q, Q₀.Normal ∧ Q₀.index = 2 ∧ Nat.card Q₀ = 2 ^ u * 21 ∧
      H ≤ Q₀ := by
  have hCard : Nat.card (Q ⧸ H) = 2 ^ (u + 1) := by
    have h := H.card_eq_card_quotient_mul_card_subgroup
    rw [hQ, hH] at h
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 21) h.symm
  obtain ⟨J, hJ⟩ := Sylow.exists_subgroup_card_pow_prime (G := Q ⧸ H) 2
    (hCard.symm ▸ Nat.pow_dvd_pow 2 (Nat.le_succ u))
  have hJidx : J.index = 2 := by
    have h := J.card_mul_index
    rw [hJ, hCard, pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos u) h
  let π := QuotientGroup.mk' H
  let Q₀ := J.comap π
  have hidx : Q₀.index = 2 := (J.index_comap_of_surjective (QuotientGroup.mk'_surjective H)).trans hJidx
  have hQ₀card : Nat.card Q₀ = 2 ^ u * 21 := by
    have h := Q₀.card_mul_index
    rw [hidx, hQ, pow_succ, mul_right_comm (2 ^ u) 2] at h
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h
  exact ⟨Q₀, Subgroup.normal_of_index_eq_two hidx, hidx, hQ₀card, QuotientGroup.le_comap_mk' H J⟩

/-- A binary extension over a core-free quotient with normal Hall subgroup
of order twenty-one has the tower indexed by the quotient's binary exponent. -/
theorem oddTwentyOneSolvableCoreTower_of_quotient {r : ℕ} :
    ∀ (u : ℕ) (E : FiniteGrp.{0}) (Q : Type) [Group Q] [Finite Q]
      (f : E →* Q), Function.Surjective f → Nat.card f.ker = 2 ^ r →
      (∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) →
      Nat.card Q = 2 ^ u * 21 →
      ∀ H : Subgroup Q, H.Normal → Nat.card H = 21 →
      OddTwentyOneSolvableCoreTower r u E := by
  intro u
  induction u with
  | zero =>
    intro E Q _ _ f hf hker hcore hQ H hHN hH
    let : H.Normal := hHN
    exact solvableOddTwentyOneCoreLayer_of_quotient f hf hker hcore hQ H hH
  | succ u ih =>
    intro E Q _ _ f hf hker hcore hQ H hHN hH
    let : H.Normal := hHN
    obtain ⟨Q₀, hQ₀N, hQ₀idx, hQ₀, hHle⟩ := exists_indexTwo_over_hall_oddTwentyOne hQ H hH
    let : Q₀.Normal := hQ₀N
    let H₀ := H.subgroupOf Q₀
    have hH₀N : H₀.Normal := inferInstanceAs (H.comap Q₀.subtype).Normal
    have hH₀ : Nat.card H₀ = 21 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHle).toEquiv).trans hH
    obtain ⟨L, hLN, hLidx, hL, f₀, hf₀, hk₀, _, _, hcore₀⟩ :=
      exists_indexTwo_subgroup_binary_core_quotient f hf hker hcore Q₀ hQ₀idx
    let : L.Normal := hLN
    have hLquot : Nat.card (E ⧸ L) = 2 := L.index_eq_card.symm.trans hLidx
    let e : E ⧸ L ≃* CyclicPrime 2 := mulEquivOfPrimeCardEq hLquot (by simp [CyclicPrime])
    have hLcard : Nat.card L = 2 ^ (r + u) * 21 := by
      rw [hL, hQ₀, pow_add]
      ac_rfl
    exact ⟨solvableOddTwentyOneCoreLayer_of_quotient f hf hker hcore hQ H hH,
      FiniteGrp.of L, hLcard, ih (FiniteGrp.of L) Q₀ f₀ hf₀ hk₀ hcore₀ hQ₀ H₀ hH₀N hH₀,
      ⟨extensionOfQuotient L e⟩⟩

/-- Every solvable group of odd part twenty-one lies over a tower of length
zero, one, or two, corresponding to quotient order 21, 42, or 84. -/
theorem oddTwentyOneSolvableCoreTower_cover {E : FiniteGrp.{0}} [Group.IsSolvable E] {a : ℕ}
    (hE : Nat.card E = 2 ^ a * 21) :
    ∃ u ≤ 2, u ≤ a ∧ OddTwentyOneSolvableCoreTower (a - u) u E := by
  let P : Sylow 2 E := Classical.choice inferInstance
  let Q := E ⧸ P.normalCore
  let : Group.IsSolvable Q := (isSolvable_iff_sylow_core_quotient P).mp inferInstance
  obtain ⟨u, hua, hQ, _⟩ := exists_card_sylow_core_quotient P hE (by decide)
  have hcore (N : Subgroup Q) (hN : N.Normal) (hNp : IsPGroup 2 N) : N = ⊥ := by
    let : N.Normal := hN
    exact normal_pgroup_eq_bot_sylowCore_quotient P N hNp
  obtain ⟨hu, H, hHN, hH⟩ := normal_hall_oddTwentyOne_and_exponent_le_two_of_solvable hQ hcore
  obtain ⟨r, hr⟩ := (P.isPGroup'.to_le P.normalCore_le).exists_card_eq
  have hrs : r + u = a := by
    have h := P.normalCore.card_mul_index
    rw [hr, P.normalCore.index_eq_card, hQ, ← mul_assoc, ← pow_add, hE] at h
    exact Nat.pow_right_injective (by decide)
      (Nat.eq_of_mul_eq_mul_right (by decide) h)
  let f := QuotientGroup.mk' P.normalCore
  have hker : Nat.card f.ker = 2 ^ (a - u) := by
    rw [QuotientGroup.ker_mk', hr, show a - u = r by omega]
  exact ⟨u, hu, hua, oddTwentyOneSolvableCoreTower_of_quotient u E Q f
    (QuotientGroup.mk'_surjective _) hker hcore hQ H hHN hH⟩

/-- The three solvable tower lengths can be used as separate finite
counting families. -/
theorem oddTwentyOneSolvableCoreTower_cases {E : FiniteGrp.{0}} {a : ℕ}
    (hE : Nat.card E = 2 ^ a * 21) (hsolv : Group.IsSolvable E) :
    OddTwentyOneSolvableCoreTower a 0 E ∨
      (1 ≤ a ∧ OddTwentyOneSolvableCoreTower (a - 1) 1 E) ∨
      (2 ≤ a ∧ OddTwentyOneSolvableCoreTower (a - 2) 2 E) := by
  let : Group.IsSolvable E := hsolv
  obtain ⟨u, hu, hua, hTower⟩ := oddTwentyOneSolvableCoreTower_cover hE
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
  · exact Or.inl (by simpa only [Nat.sub_zero] using hTower)
  · exact Or.inr (Or.inl ⟨hua, hTower⟩)
  · exact Or.inr (Or.inr ⟨hua, hTower⟩)

end Erdos1160

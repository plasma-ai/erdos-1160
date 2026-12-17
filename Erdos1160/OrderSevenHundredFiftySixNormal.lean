module

public import Erdos1160.NormalPrime
import Erdos1160.OrderTwoHundredFiftyTwo
import Erdos1160.OrderOneHundredEight

/-!
# Normal Sylow seven subgroups at order 756

Every proper divisor of 756 divisible by seven forces a normal Sylow
seven subgroup. If the whole quotient is cyclic of order seven, its
action on the normal complement fixes a Sylow two subgroup and then
fixes the entire complement.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos1160

private theorem order108_centralizes_seven {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (P K : Subgroup G) [K.Normal]
    (hP : IsPGroup 7 P) (hK : Nat.card K = 108) : K ≤ Subgroup.centralizer (P : Set G) := by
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
  have hSinfo (S : Sylow 2 K) : Nat.card S = 4 ∧ S.index = 27 :=
    sylow_card_index_of_card_eq_prime_pow_mul (a := 2) (k := 27) S hK (by decide)
  let R : Sylow 2 K := Classical.choice inferInstance
  have hnd : ¬ 7 ∣ Nat.card (Sylow 2 K) := by
    intro hd
    have hdiv : Nat.card (Sylow 2 K) ∣ 27 := (hSinfo R).2 ▸ R.card_dvd_index
    exact (by decide : ¬ 7 ∣ 27) (hd.trans hdiv)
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
  have hFfour : 4 ∣ Nat.card F := (hSinfo S).1 ▸ Subgroup.card_dvd_of_le hSF
  have hFdiv : Nat.card F ∣ 108 := hK ▸ F.card_subgroup_dvd_card
  have hFmod : 108 ≡ Nat.card F [MOD 7] := by
    have h := hP.card_modEq_card_fixedPoints K
    rwa [← hfixed, hK] at h
  have hFcert : ∀ d : Fin 109, 4 ∣ (d : ℕ) → (d : ℕ) ∣ 108 →
      108 ≡ (d : ℕ) [MOD 7] → (d : ℕ) = 108 := by
    decide +kernel
  have hFhi := Nat.le_of_dvd (by decide : 0 < 108) hFdiv
  have hFcard : Nat.card F = 108 := hFcert ⟨Nat.card F, Nat.lt_succ_of_le hFhi⟩ hFfour hFdiv hFmod
  have hFtop : F = ⊤ := F.eq_top_of_card_eq (hFcard.trans hK.symm)
  intro k hk
  exact show (⟨k, hk⟩ : K) ∈ F from hFtop ▸ Subgroup.mem_top _

private theorem unique_sylow_seven_of_card_proper_dvd756 {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (hd : Nat.card G ∣ 756) (hne : Nat.card G ≠ 756)
    (h7 : 7 ∣ Nat.card G) : Subsingleton (Sylow 7 G) := by
  obtain ⟨m, hm⟩ := h7
  have hmd : m ∣ 108 :=
    (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp (hm ▸ hd)
  let P : Sylow 7 G := default
  have hP : Nat.card P = 7 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) hm
      (fun h => (by decide : ¬ 7 ∣ 108) (h.trans hmd))
  have hsd := P.card_dvd_index.trans (hP.2.symm ▸ hmd)
  have htest : ∀ d : Fin 109, (d : ℕ) ∣ 108 → (d : ℕ) ≡ 1 [MOD 7] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 36 := by decide +kernel
  rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hsd)⟩
      hsd (card_sylow_modEq_one 7 G) with hs | hs
  · exact Finite.card_le_one_iff_subsingleton.mp hs.le
  · have h36 : 36 ∣ m := hs ▸ (hP.2 ▸ P.card_dvd_index)
    have htest : ∀ d : Fin 109, 36 ∣ (d : ℕ) → (d : ℕ) ∣ 108 →
        (d : ℕ) = 36 ∨ (d : ℕ) = 108 := by decide +kernel
    have h36' : m = 36 := (htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hmd)⟩
      h36 hmd).resolve_right fun h => hne (hm.trans (congrArg (7 * ·) h))
    have hG : Nat.card G = 252 := hm.trans (congrArg (7 * ·) h36')
    obtain ⟨R, hR, hRc⟩ := exists_normal_seven_of_card_two_hundred_fifty_two hG
    let Q : Sylow 7 G := Sylow.ofCard R (by rw [hRc, hG]; decide +kernel)
    let : Unique (Sylow 7 G) := Q.unique_of_normal hR
    infer_instance

private theorem normal_seven_from_proper_normal_subgroup_of_order756
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 756) (K : Subgroup G) [K.Normal]
    (hK : K ≠ ⊤) (h7 : 7 ∣ Nat.card K) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 7 := by
  have hKd := hG ▸ K.card_subgroup_dvd_card
  have hKne : Nat.card K ≠ 756 := fun h => hK (K.eq_top_of_card_eq (h.trans hG.symm))
  let : Subsingleton (Sylow 7 K) := unique_sylow_seven_of_card_proper_dvd756 hKd hKne h7
  obtain ⟨m, hm⟩ := h7
  have hmd : m ∣ 108 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp (hm ▸ hKd)
  let P : Sylow 7 K := default
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) hm
    (fun h => (by decide : ¬ 7 ∣ 108) (h.trans hmd))).1
  let : (P : Subgroup K).Characteristic := P.characteristic_of_subsingleton
  exact ⟨(P : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hP⟩

/-- An order-756 group without a normal subgroup of order seven is simple. -/
theorem isSimpleGroup_of_no_normal_seven_order756 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 756) (hn : ¬ ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 7) :
    IsSimpleGroup G := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  refine ⟨fun K _ => ?_⟩
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  by_cases htop : K = ⊤
  · exact Or.inr htop
  exfalso
  by_cases h7 : 7 ∣ Nat.card K
  · exact hn (normal_seven_from_proper_normal_subgroup_of_order756 hG K htop h7)
  let q := QuotientGroup.mk' K
  have hq := QuotientGroup.mk'_surjective K
  have hprod := K.card_mul_index
  rw [K.index_eq_card, hG] at hprod
  have hQd : Nat.card (G ⧸ K) ∣ 756 := hprod ▸ dvd_mul_left _ _
  have hQne : Nat.card (G ⧸ K) ≠ 756 := by
    intro h
    rw [h] at hprod
    exact hbot (K.eq_bot_of_card_eq (by omega))
  have hQ7 : 7 ∣ Nat.card (G ⧸ K) :=
    (Nat.prime_seven.dvd_mul.mp (hprod.symm ▸ (by decide : 7 ∣ 756))).resolve_left h7
  let : Subsingleton (Sylow 7 (G ⧸ K)) :=
    unique_sylow_seven_of_card_proper_dvd756 hQd hQne hQ7
  let P : Sylow 7 G := default
  let R := P.mapSurjective hq
  let : (R : Subgroup (G ⧸ K)).Normal := R.normal_of_subsingleton
  let T := (R : Subgroup (G ⧸ K)).comap q
  have hPT : (P : Subgroup G) ≤ T := Subgroup.le_comap_map q (P : Subgroup G)
  have hP : Nat.card P = 7 ∧ P.index = 108 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 108) hG (by decide)
  have hT7 : 7 ∣ Nat.card T := hP.1 ▸ Subgroup.card_dvd_of_le hPT
  by_cases hTtop : T = ⊤
  · have hRtop : (R : Subgroup (G ⧸ K)) = ⊤ :=
      (Subgroup.comap_injective hq) (by simpa only [Subgroup.comap_top] using hTtop)
    obtain ⟨m, hm⟩ := hQ7
    have hmd : m ∣ 108 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp (hm ▸ hQd)
    have hRc : Nat.card R = 7 := (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) hm
      (fun h => (by decide : ¬ 7 ∣ 108) (h.trans hmd))).1
    have hQ : Nat.card (G ⧸ K) = 7 := by
      change Nat.card (R : Subgroup (G ⧸ K)) = 7 at hRc
      rwa [hRtop, Subgroup.card_top] at hRc
    rw [hQ] at hprod
    have hK : Nat.card K = 108 := by omega
    have hKcentral := order108_centralizes_seven (P : Subgroup G) K P.isPGroup' hK
    have hcomp : K.IsComplement' (P : Subgroup G) :=
      Subgroup.isComplement'_of_coprime (by rw [hK, hP.1, hG]) (by rw [hK, hP.1]; decide)
    have hNtop : Subgroup.normalizer (P : Set G) = ⊤ := top_unique (hcomp.sup_eq_top ▸
      sup_le (hKcentral.trans (Subgroup.centralizer_le_normalizer _)) P.le_normalizer)
    exact hn ⟨P, Subgroup.normalizer_eq_top_iff.mp hNtop, hP.1⟩
  · exact hn (normal_seven_from_proper_normal_subgroup_of_order756 hG T hTtop hT7)

/-- At most 56052 nonsimple isomorphism classes have order 756. -/
theorem gWith_nonsimple_order756_le :
    gWith (fun G : FiniteGrp.{0} => ¬ IsSimpleGroup G) 756 ≤ 56052 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hcover : classesWith (fun G : FiniteGrp.{0} => ¬ IsSimpleGroup G) 756 ⊆
      classesWith (HasNormalPrime 7) 756 := by
    rintro _ ⟨G, ⟨hG, hns⟩, rfl⟩
    have hP : HasNormalPrime 7 G := by
      by_contra! h
      exact hns (isSimpleGroup_of_no_normal_seven_order756 hG h)
    exact ⟨G, ⟨hG, hP⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    ((normal_prime_classes_le 7 108 (by decide)).trans
      (Nat.mul_le_mul_left 108 g_one_hundred_eight_le_519))

end Erdos1160

/-- info: 'Erdos1160.gWith_nonsimple_order756_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsimple_order756_le

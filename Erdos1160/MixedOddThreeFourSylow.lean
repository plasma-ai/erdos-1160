module

public import Erdos1160.BinaryInvolutionSum
public import Erdos1160.FourSylowThree
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.TwoThreeFourCoprimeLiftCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FrattiniInvolutionLift
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.OrderNinetySixSymmetricFour
import Erdos1160.RestrictedKernelCount
import all Erdos1160.SymmetricFourCentralExtension
import all Erdos1160.TwoThreeFourKernelEightCount
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The kernel of the action on four Sylow three subgroups

The kernel centralizes every order-three lift. In the symmetric quotient
case this fixes the rotation automorphism in the extension chart.
-/

@[expose] public section

open CategoryTheory Equiv Finset

namespace Erdos1160

/-- The action kernel centralizes every Sylow subgroup of prime order when
there is more than one such subgroup. -/
theorem sylow_action_ker_le_centralizer_of_card_eq_prime {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card P = p)
    (hcount : 1 < Nat.card (Sylow p G)) (P : Sylow p G) :
    (MulAction.toPermHom G (Sylow p G)).ker ≤ Subgroup.centralizer (P : Set G) := by
  let f := MulAction.toPermHom G (Sylow p G)
  have hnorm : f.ker ≤ Subgroup.normalizer (P : Set G) := by
    intro x hx
    exact Sylow.smul_eq_iff_mem_normalizer.mp
      (congrArg (fun v : Equiv.Perm (Sylow p G) => v P) (MonoidHom.mem_ker.mp hx))
  have hcop : (Nat.card f.ker).Coprime (Nat.card P) := by
    rw [hP P, Nat.coprime_comm]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (not_dvd_card_sylow_action_ker_of_card_eq_prime hP hcount)
  have hinf : f.ker ⊓ P.toSubgroup = ⊥ :=
    disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard hcop)
  apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
  rw [eq_bot_iff, ← hinf]
  exact le_inf (Subgroup.commutator_le_left _ _)
    (Subgroup.le_normalizer_iff_commutator_le_right.mp hnorm)

/-- At odd part three the action kernel on four Sylow three subgroups
commutes with every element whose cube is one. -/
theorem commute_of_mem_four_sylow_three_action_ker {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] {a : ℕ} (hG : Nat.card G = 3 * 2 ^ a)
    (hc : Nat.card (Sylow 3 G) = 4) {x y : G}
    (hx : x ∈ (MulAction.toPermHom G (Sylow 3 G)).ker) (hy : y ^ 3 = 1) : Commute x y := by
  have hP (P : Sylow 3 G) : Nat.card P = 3 :=
    (sylow_card_index_of_card_eq_two_pow_mul_prime P (by decide) (hG.trans (mul_comm _ _))).1
  have hY : IsPGroup 3 (Subgroup.zpowers y) := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr hy) with h | h
    · exact IsPGroup.of_card (n := 0) ((Nat.card_zpowers y).trans h)
    · exact IsPGroup.of_card (n := 1) (by simpa only [pow_one, Nat.card_zpowers] using h)
  obtain ⟨P, hyP⟩ := hY.exists_le_sylow
  have hcentral := sylow_action_ker_le_centralizer_of_card_eq_prime hP (by rw [hc]; decide) P hx
  exact (Subgroup.mem_centralizer_iff.mp hcentral y (hyP (Subgroup.mem_zpowers y))).symm

/-- When the order-three lifts centralize a binary kernel, only the
involutive Frattini action of the transposition and the two relator
values contribute to the class count. -/
theorem gWith_two_three_four_of_centralizing_three_lifts_le
    {N Q : Type} [Group N] [Finite N] [Group Q] (hN : IsPGroup 2 N)
    {m : ℕ} (hm : Nat.card N ∣ m) (hmod : m % 3 = 1) {a b : Q} (ha : a ^ 2 = 1)
    (hb : b ^ 3 = 1) (hab : (a * b) ^ 4 = 1) (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤) :
    gWith (fun G => ∃ S : GroupExtension N G Q, ∀ y : G, y ^ 3 = 1 → S.conjAct y = 1)
      (24 * Nat.card N) ≤
      Nat.card {c : MulAut N // frattiniQuotientMulAut N c ^ 2 = 1} *
        Nat.card (Subgroup.center N) ^ 2 := by
  classical
  let I := {c : MulAut N // frattiniQuotientMulAut N c ^ 2 = 1}
  let R (c : I) := {u : N // MulAut.conj u = c.val ^ 2} ×
    {v : N // MulAut.conj v = c.val ^ 4}
  let d (j : Σ c : I, R c) : TwoThreeFourLiftData N :=
    ⟨fun t => if t then 1 else j.1.val, j.2.1.val, j.2.2.val⟩
  let model (j : Σ c : I, R c) : FiniteGrp.{0} :=
    have : Finite (TwoThreeFourLiftGroup (d j)) := (twoThreeFourLiftGroup_finite_card_le (d j)).1
    FiniteGrp.of (TwoThreeFourLiftGroup (d j))
  have hsub : classesWith (fun G => ∃ S : GroupExtension N G Q,
      ∀ y : G, y ^ 3 = 1 → S.conjAct y = 1) (24 * Nat.card N) ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, S, hcentral⟩, rfl⟩
    obtain ⟨data, hr⟩ := TwoThreeFourLiftData.exists_realized_of_coprime_lift_power S hm hmod ha hb hab
    have hd := hr.innerAdmissible
    have hr' := hr
    obtain ⟨lift, hx, _, hconj, _, hc, _⟩ := hr'
    have haction (t : Bool) : data.action t = S.conjAct (lift t) := by
      apply MulEquiv.ext
      intro n
      apply S.inl_injective
      rw [S.inl_conjAct_comm, hconj t, mul_inv_cancel_right]
    have htrue : data.action true = 1 := (haction true).trans (hcentral _ hc)
    have hfalse : frattiniQuotientMulAut N (data.action false) ^ 2 = 1 := by
      rw [haction]
      exact frattiniQuotientMulAut_extension_lift_sq_eq_one hN S (by rw [hx, ha])
    let j : Σ c : I, R c := ⟨⟨data.action false, hfalse⟩,
      ⟨data.square, hd.square_inner.symm⟩,
      ⟨data.fourth, by simpa only [htrue, mul_one] using hd.fourth_inner.symm⟩⟩
    have hj : d j = data := by
      rcases data with ⟨act, u, v⟩
      change TwoThreeFourLiftData.mk (fun t => if t then 1 else act false) u v = _
      congr 1
      funext t
      cases t
      · rfl
      · exact htrue.symm
    have hrj : (d j).Realized S a b := hj.symm ▸ hr
    obtain ⟨f, hf⟩ := hrj.surjects hgen
    let : Finite (TwoThreeFourLiftGroup (d j)) := (twoThreeFourLiftGroup_finite_card_le (d j)).1
    have hle := (twoThreeFourLiftGroup_finite_card_le (d j)).2
    have hge := Nat.card_le_card_of_surjective f hf
    have hcard : Nat.card (TwoThreeFourLiftGroup (d j)) = Nat.card G := by
      rw [hG]
      exact le_antisymm (by simpa only [mul_comm] using hle) (hG ▸ hge)
    exact ⟨j, (cls_eq_iff (model j) G).2 ⟨MulEquiv.ofBijective f
      ((Nat.bijective_iff_surjective_and_card f).2 ⟨hf, hcard⟩)⟩⟩
  let : Fintype I := Fintype.ofFinite _
  have hR (c : I) : Nat.card (R c) ≤ Nat.card (Subgroup.center N) ^ 2 := by
    dsimp only [R]
    rw [Nat.card_prod, show Nat.card (Subgroup.center N) ^ 2 = _ from pow_two _]
    exact Nat.mul_le_mul (card_conj_fiber_le _) (card_conj_fiber_le _)
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card (Σ c : I, R c) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ c : I, Nat.card (R c) := Nat.card_sigma
    _ ≤ ∑ _c : I, Nat.card (Subgroup.center N) ^ 2 := Finset.sum_le_sum fun c _ => hR c
    _ = Nat.card I * Nat.card (Subgroup.center N) ^ 2 := by simp [← Nat.card_eq_fintype_card]

/-- Count the extensions whose binary kernel is the kernel of the action
on four Sylow three subgroups. The bound uses the rank of the binary kernel
and the order of its center. -/
theorem gWith_four_sylow_three_action_kernel_le {N Q : Type} [Group N] [Finite N] [Group Q]
    [Fact (Nat.Prime 3)] {n : ℕ} (hN : Nat.card N = 2 ^ n) {a b : Q} (ha : a ^ 2 = 1)
    (hb : b ^ 3 = 1) (hab : (a * b) ^ 4 = 1) (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤) :
    gWith (fun G => Nat.card (Sylow 3 G) = 4 ∧ ∃ S : GroupExtension N G Q,
      S.inl.range = (MulAction.toPermHom G (Sylow 3 G)).ker) (24 * Nat.card N) ≤
      binaryInvolutionSum (Group.rank N) * 2 ^ (Group.rank N * (n - Group.rank N)) *
        Nat.card (Subgroup.center N) ^ 2 := by
  have hP : IsPGroup 2 N := IsPGroup.of_card hN
  have hm : Nat.card N ∣ (4 : ℕ) ^ n := hN ▸ pow_dvd_pow_of_dvd (by decide : (2 : ℕ) ∣ 4) n
  have hmod : (4 : ℕ) ^ n % 3 = 1 := by rw [Nat.pow_mod]; simp
  have hbound := gWith_two_three_four_of_centralizing_three_lifts_le hP hm hmod ha hb hab hgen
  apply le_trans _ (hbound.trans (Nat.mul_le_mul_right _
    (card_mulAut_frattini_involutive_le_involutionSum N hP hN)))
  apply Set.ncard_le_ncard _ (classesWith_finite _ _)
  apply Set.image_mono
  rintro G ⟨hG, hc, S, hker⟩
  have hsize : Nat.card G = 3 * 2 ^ (n + 3) := by rw [hG, hN, pow_add]; omega
  refine ⟨hG, S, fun y hy => ?_⟩
  apply MulEquiv.ext
  intro x
  apply S.inl_injective
  have hx : S.inl x ∈ (MulAction.toPermHom G (Sylow 3 G)).ker := hker ▸ ⟨x, rfl⟩
  have hcomm := (commute_of_mem_four_sylow_three_action_ker hsize hc hx hy).symm
  rw [S.inl_conjAct_comm, hcomm.eq, mul_inv_cancel_right]
  rfl

/-- When the Sylow two subgroup is nonnormal, the action on four Sylow three
subgroups is all of the symmetric group. Its kernel has order `2^n`. -/
theorem exists_four_sylow_three_symmetric_action {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 24 * 2 ^ n) (hc : Nat.card (Sylow 3 G) = 4) (h2 : ¬ HasNormalSylowTwo G) :
    ∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 2 ^ n ∧
      f.ker = (MulAction.toPermHom G (Sylow 3 G)).ker := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hG' : Nat.card G = 3 * 2 ^ (n + 3) := by rw [hG, pow_add]; omega
  let u := MulAction.toPermHom G (Sylow 3 G)
  let e : Sylow 3 G ≃ Fin 4 := (Finite.equivFin (Sylow 3 G)).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hker : f.ker = u.ker := by
    ext x
    change e.permCongrHom (u x) = 1 ↔ u x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  have hP (P : Sylow 3 G) : Nat.card P = 3 :=
    (sylow_card_index_of_card_eq_two_pow_mul_prime P (by decide) (hG'.trans (mul_comm _ _))).1
  have hprod := Subgroup.card_ker_mul_card_range f
  have hthree : 3 ∣ Nat.card f.range := by
    have hd : 3 ∣ Nat.card G := hG' ▸ Nat.dvd_mul_right _ _
    rw [← hprod] at hd
    apply (Nat.prime_three.dvd_mul.mp hd).resolve_left
    rw [hker]
    exact not_dvd_card_sylow_action_ker_of_card_eq_prime hP (by rw [hc]; decide)
  let P : Sylow 3 G := default
  have hfour : 4 ∣ Nat.card f.range := by
    have hle : f.ker ≤ Subgroup.normalizer (P : Set G) := by
      rw [hker]
      intro x hx
      exact Sylow.smul_eq_iff_mem_normalizer.mp
        (congrArg (fun v : Perm (Sylow 3 G) => v P) (MonoidHom.mem_ker.mp hx))
    have hh := Subgroup.index_dvd_of_le hle
    rwa [P.card_eq_index_normalizer.symm.trans hc, Subgroup.index_ker f] at hh
  have hS : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hb : Nat.card f.range ≤ 24 := Nat.le_of_dvd (by decide) (hS ▸ f.range.card_subgroup_dvd_card)
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd hthree hfour
  have htop : Nat.card f.range = 24 := by
    by_contra! h
    have hindex := f.range.card_mul_index
    rw [show Nat.card f.range = 12 by omega, hS] at hindex
    have hAlt : f.range = alternatingGroup (Fin 4) :=
      Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by omega)
    let v := (MulEquiv.subgroupCongr hAlt).toMonoidHom.comp f.rangeRestrict
    have hv := (MulEquiv.subgroupCongr hAlt).surjective.comp f.rangeRestrict_surjective
    let L := alternatingGroup.kleinFour (Fin 4)
    let M := L.comap v
    let : L.Characteristic := alternatingGroup.characteristic_kleinFour (by simp)
    have hLcard := (alternatingGroup.kleinFour_isKleinFour (α := Fin 4) (by simp)).card_four
    have hLindex := L.card_mul_index
    rw [hLcard, alternatingGroup.card_of_card_eq_four (by simp)] at hLindex
    have hM := M.card_mul_index
    change Nat.card M * (L.comap v).index = Nat.card G at hM
    rw [L.index_comap_of_surjective hv, show L.index = 3 by omega, hG'] at hM
    have hMc : Nat.card M = 2 ^ (Nat.card G).factorization 2 := by
      rw [hG', Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) (by positivity),
        Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ (3 : ℕ)), zero_add]
      omega
    exact h2 ⟨Sylow.ofCard M hMc, inferInstanceAs M.Normal⟩
  rw [htop, hG] at hprod
  exact ⟨f, MonoidHom.range_eq_top.mp (f.range.eq_top_of_card_eq (htop.trans hS.symm)), by omega, hker⟩

/-- Sum the four-Sylow bound over the ranks of the binary action kernel. -/
theorem gWith_mixed_odd_three_four_sylow_le_sum_rank (n : ℕ) [Fact (Nat.Prime 3)] :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ Nat.card (Sylow 3 G) = 4) (24 * 2 ^ n) ≤
      ∑ r : Fin (n + 1), gWith (fun N => Group.rank N = r.val) (2 ^ n) *
        (binaryInvolutionSum r.val * 2 ^ (r.val * (n - r.val)) * (2 ^ n) ^ 2) := by
  let P (N G : FiniteGrp.{0}) := Nat.card (Sylow 3 G) = 4 ∧
    ∃ S : GroupExtension N G (Perm (Fin 4)),
      S.inl.range = (MulAction.toPermHom G (Sylow 3 G)).ker
  let Q (r : Fin (n + 1)) (G : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ n ∧ Group.rank N = r.val ∧ P N G
  apply (Higman.gWith_le_sum_of_order_cover Q ?_).trans
  · apply sum_le_sum
    intro r _
    apply gWith_by_restricted_kernel_le _ P
    · rintro N N' G e ⟨hc, S, hS⟩
      refine ⟨hc, changeKernel e S, ?_⟩
      rw [(changeKernel e S).range_inl_eq_ker_rightHom, changeKernel, ← S.range_inl_eq_ker_rightHom]
      exact hS
    · intro N hN hr
      have hc := gWith_four_sylow_three_action_kernel_le hN twoPermutation_sq threePermutation_cube
        two_mul_threePermutation_fourth symmetric_four_two_three_generates
      have hz : Nat.card (Subgroup.center N) ≤ 2 ^ n :=
        hN ▸ Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      rw [hN, hr] at hc
      exact hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _))
  · rintro G hG ⟨h2, hc⟩
    obtain ⟨f, hf, hK, hker⟩ := exists_four_sylow_three_symmetric_action hG hc h2
    let S := extensionOfQuotient f.ker (QuotientGroup.quotientKerEquivOfSurjective f hf)
    have hS : S.inl.range = (MulAction.toPermHom G (Sylow 3 G)).ker := by
      change f.ker.subtype.range = _
      rw [Subgroup.range_subtype, hker]
    let r : Fin (n + 1) := ⟨Group.rank f.ker, Nat.lt_succ_of_le (rank_le_of_card_two_pow f.ker hK)⟩
    exact ⟨r, FiniteGrp.of f.ker, hK, rfl, hc, S, hS⟩

end Erdos1160

/-- info: 'Erdos1160.commute_of_mem_four_sylow_three_action_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.commute_of_mem_four_sylow_three_action_ker

/-- info: 'Erdos1160.gWith_two_three_four_of_centralizing_three_lifts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_two_three_four_of_centralizing_three_lifts_le

/-- info: 'Erdos1160.gWith_four_sylow_three_action_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_four_sylow_three_action_kernel_le

/-- info: 'Erdos1160.gWith_mixed_odd_three_four_sylow_le_sum_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_mixed_odd_three_four_sylow_le_sum_rank

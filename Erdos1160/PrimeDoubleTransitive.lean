module

public import Erdos1160.CentralPrimeSubgroup
public import Erdos1160.SylowCore
public import Erdos1160.TwoInvolutions
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

namespace Erdos1160

open MulAction Subgroup

private theorem exists_equivariant_fixed_point_involutions
    {G X : Type*} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X]
    [IsPretransitive G X] [IsMultiplyPretransitive G X 2] (x : X)
    (hC : IsPGroup 2 (stabilizer G x)) (hC2 : 2 ∣ Nat.card (stabilizer G x)) :
    ∃ t : X → G, (∀ y, (t y) ^ 2 = 1) ∧ (∀ y z, t y • z = z ↔ z = y) ∧
      ∀ g y, t (g • y) = g * t y * g⁻¹ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let C := stabilizer G x
  obtain ⟨Z, hZ, hZc, _⟩ := exists_central_prime_le_normal hC (⊤ : Subgroup C)
    (by simpa only [card_top] using hC2)
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := Z) 2 (by rw [hZ])
  let a : G := (s : C)
  have ha2 : a ^ 2 = 1 := by
    have h := pow_orderOf_eq_one s
    rw [hs] at h
    exact congrArg (fun z : Z => ((z : C) : G)) h
  have haX : a • x = x := (s : C).property
  have ha_ne : a ≠ 1 := by
    intro h
    have he : s = 1 := Subtype.ext (Subtype.ext h)
    simp only [he, orderOf_one] at hs
    norm_num at hs
  have hcentral (g : G) (hg : g • x = x) : g * a = a * g := by
    let u : C := ⟨g, hg⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp (hZc s.property) u)
  have hfixed (y : X) : a • y = y ↔ y = x := by
    refine ⟨?_, fun h => h ▸ haX⟩
    intro h
    by_contra hy
    have hall (z : X) : a • z = z := by
      by_cases hz : z = x
      · exact hz ▸ haX
      obtain ⟨g, hgx, hgy⟩ := is_two_pretransitive_iff.mp
        (inferInstance : IsMultiplyPretransitive G X 2) (Ne.symm hy) (Ne.symm hz)
      rw [← hgy, ← mul_smul, ← hcentral g hgx, mul_smul, h]
    exact ha_ne (FaithfulSMul.eq_of_smul_eq_smul (α := X) (by simpa using hall))
  choose r hr using (exists_smul_eq G x : ∀ y : X, ∃ g : G, g • x = y)
  let t (y : X) := r y * a * (r y)⁻¹
  have hty (y : X) : t y = r y * a * (r y)⁻¹ := rfl
  refine ⟨t, fun y => ?_, fun y z => ?_, fun g y => ?_⟩
  · rw [hty, conj_pow, ha2, mul_one, mul_inv_cancel]
  · constructor
    · intro hz
      have hf : a • ((r y)⁻¹ • z) = (r y)⁻¹ • z := by
        rw [hty, mul_smul, mul_smul] at hz
        calc
          _ = (r y)⁻¹ • (r y • (a • ((r y)⁻¹ • z))) := (inv_smul_smul _ _).symm
          _ = _ := congrArg (fun u : X => (r y)⁻¹ • u) hz
      calc
        z = r y • ((r y)⁻¹ • z) := (smul_inv_smul _ _).symm
        _ = r y • x := congrArg (fun w : X => r y • w) ((hfixed _).mp hf)
        _ = y := hr y
    · intro hz
      subst z
      rw [hty, mul_smul, mul_smul, inv_smul_eq_iff.mpr (hr y).symm, haX, hr y]
  · let u := (r (g • y))⁻¹ * g * r y
    have hu : u • x = x := by
      simp only [u, mul_smul, hr y]
      exact inv_smul_eq_iff.mpr (hr (g • y)).symm
    have huc : u * a * u⁻¹ = a := by
      rw [hcentral u hu, mul_assoc, mul_inv_cancel, mul_one]
    calc
      t (g • y) = r (g • y) * (u * a * u⁻¹) * (r (g • y))⁻¹ := by rw [hty, huc]
      _ = g * t y * g⁻¹ := by dsimp [t, u]; group

private theorem prime_cycle_transitive {G X : Type*} [Group G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] {p : ℕ} (hp : p.Prime) (hX : Nat.card X = p)
    {v : G} (hv : orderOf v = p) (x : X) : ∀ y : X, ∃ n : ℕ, v ^ n • x = y := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let τ := toPermHom G X v
  have hτord : orderOf τ = p := by
    rw [orderOf_injective (toPermHom G X) (fun u w h => FaithfulSMul.eq_of_smul_eq_smul
      (α := X) (Equiv.congr_fun h)) v, hv]
  have hX' : Fintype.card X = p := Nat.card_eq_fintype_card.symm.trans hX
  have hcycle := Equiv.Perm.isCycle_of_prime_order'' (hX'.symm ▸ hp) (hτord.trans hX'.symm)
  have hsupp : τ.support = Finset.univ :=
    Finset.eq_univ_of_card τ.support (hcycle.orderOf.symm.trans (hτord.trans hX'.symm))
  have hc : τ.IsCycleOn ((Finset.univ : Finset X) : Set X) := by
    have hset : {y : X | τ y ≠ y} = (Finset.univ : Finset X) := by
      ext y
      simp only [Set.mem_ofPred_eq, ← Equiv.Perm.mem_support, hsupp, Finset.mem_coe]
    exact hset ▸ hcycle.isCycleOn
  intro y
  obtain ⟨n, _, hn⟩ := hc.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
  refine ⟨n, ?_⟩
  change (toPermHom G X (v ^ n)) x = y
  rw [map_pow]
  exact hn

/-- A faithful doubly transitive action of odd prime degree and two-power
stabilizer has a normal Sylow subgroup of the degree prime. -/
theorem prime_sylow_normal_of_double_transitive
    {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    [IsPretransitive G X] [IsMultiplyPretransitive G X 2] {p a : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ a * p) (hX : Nat.card X = p)
    (x : X) (P : Sylow p G) : (P : Subgroup G).Normal := by
  have hp : p.Prime := Fact.out
  rcases eq_or_ne a 0 with rfl | ha
  · have hP := (sylow_card_index_of_card_eq_two_pow_mul_prime P hp2 hG).2
    have htop : (P : Subgroup G) = ⊤ := Subgroup.index_eq_one.mp (by simpa using hP)
    rw [htop]
    infer_instance
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hC : Nat.card (stabilizer G x) = 2 ^ a := by
    have h := (stabilizer G x).index_mul_card
    rw [index_stabilizer_of_transitive G x, hX, hG, mul_comm (2 ^ a) p] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  have hC2 : 2 ∣ Nat.card (stabilizer G x) := by
    rw [hC, ← pow_one (2 : ℕ)]
    exact Nat.pow_dvd_pow 2 (Nat.pos_of_ne_zero ha)
  obtain ⟨t, ht2, htfix, htconj⟩ := exists_equivariant_fixed_point_involutions x
    (IsPGroup.of_card hC) hC2
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (hX ▸ hp.one_lt)
  obtain ⟨y, hy⟩ := exists_ne x
  let z := t x * t y
  have hznd : ¬ orderOf z ∣ 2 ^ a := by
    intro hz
    let J := Subgroup.closure ({t x, t y} : Set G)
    have hJ : Nat.card J ∣ 2 ^ (a + 1) := by
      rw [pow_succ']
      exact (card_closure_two_involutions_dvd (t x) (t y)
        (by simpa only [pow_two] using ht2 x) (by simpa only [pow_two] using ht2 y)).trans
        (Nat.mul_dvd_mul_left 2 hz)
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hJ
    have hJ2 : IsPGroup 2 J := IsPGroup.of_card hm
    obtain ⟨w, hw⟩ := hJ2.nonempty_fixed_point_of_prime_not_dvd_card X
      (hX.symm ▸ (hp.odd_of_ne_two hp2).not_two_dvd_nat)
    have hwx : (t x) • w = w := mem_fixedPoints.mp hw ⟨t x, subset_closure (by simp)⟩
    have hwy : (t y) • w = w := mem_fixedPoints.mp hw ⟨t y, subset_closure (by simp)⟩
    exact hy (((htfix y w).mp hwy).symm.trans ((htfix x w).mp hwx))
  have hd : p ∣ orderOf z := by
    by_contra h
    apply hznd
    exact ((hp.coprime_iff_not_dvd.mpr h).symm).dvd_of_dvd_mul_right
      (hG ▸ orderOf_dvd_natCard z)
  let v := z ^ (orderOf z / p)
  have hvord : orderOf v = p := orderOf_pow_orderOf_div (orderOf_pos z).ne' hd
  have hvtrans := prime_cycle_transitive hp hX hvord x
  let Z := zpowers z
  have hZtrans (w : X) : ∃ u : Z, (u : G) • x = w := by
    obtain ⟨n, hn⟩ := hvtrans w
    exact ⟨⟨v ^ n, Z.pow_mem (Z.pow_mem (mem_zpowers z) _) _⟩, hn⟩
  have hZle : Nat.card Z ≤ p := by
    rw [← hX]
    apply Nat.card_le_card_of_injective (fun u : Z => (u : G) • x)
    intro u w huw
    change (u : G) • x = (w : G) • x at huw
    apply Subtype.ext
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro b
    obtain ⟨n, rfl⟩ := hZtrans b
    have hcom (k : Z) : Commute (k : G) (n : G) := by
      obtain ⟨i, hi⟩ := mem_zpowers_iff.mp k.property
      obtain ⟨j, hj⟩ := mem_zpowers_iff.mp n.property
      rw [← hi, ← hj]
      exact (Commute.refl z).zpow_zpow i j
    rw [← mul_smul, ← mul_smul, (hcom u).eq, (hcom w).eq, mul_smul, mul_smul, huw]
  have hZ : Nat.card Z = p := Nat.le_antisymm hZle
    (Nat.le_of_dvd (Finite.card_pos) ((Nat.card_zpowers z).symm ▸ hd))
  have hti (w : X) : (t w)⁻¹ = t w := by
    exact inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using ht2 w)
  have hzconj : t x * z * (t x)⁻¹ = z⁻¹ := by
    simp only [z, mul_inv_rev, hti, ← mul_assoc]
    rw [← pow_two, ht2, one_mul]
  have hprod0 (u : X) : t u * t x ∈ Z := by
    obtain ⟨n, rfl⟩ := hvtrans u
    rw [htconj]
    have hmem : v ^ n ∈ Z := Z.pow_mem (Z.pow_mem (mem_zpowers z) _) _
    have hc : t x * (v ^ n)⁻¹ * (t x)⁻¹ ∈ Z := by
      rw [← conj_inv, ← conj_pow, ← conj_pow, hzconj]
      exact Z.inv_mem (Z.pow_mem (Z.pow_mem (Z.inv_mem (mem_zpowers z)) _) _)
    rw [show v ^ n * t x * (v ^ n)⁻¹ * t x =
      v ^ n * (t x * (v ^ n)⁻¹ * (t x)⁻¹) by rw [hti]; group]
    exact Z.mul_mem hmem hc
  have hprod (u w : X) : t u * t w ∈ Z := by
    have h := Z.mul_mem (hprod0 u) (Z.inv_mem (hprod0 w))
    have he : t u * t x * (t w * t x)⁻¹ = t u * t w := by
      rw [mul_inv_rev, hti, hti, mul_assoc (t u), ← mul_assoc (t x), ← pow_two, ht2, one_mul]
    exact he ▸ h
  have hZn : Z.Normal := by
    constructor
    intro w hw g
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hw
    rw [← conj_zpow]
    apply Z.zpow_mem
    have h := hprod (g • x) (g • y)
    rw [htconj, htconj] at h
    convert h using 1
    dsimp [z]
    group
  have hZi : Z.index = 2 ^ a := by
    have h := Z.card_mul_index
    rw [hZ, hG, mul_comm (2 ^ a) p] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  have hpnd : ¬ p ∣ Z.index := by
    rw [hZi]
    intro hd
    have hp' := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    exact hp2 (hp'.resolve_left hp.ne_one)
  let S : Sylow p G := (IsPGroup.of_card (n := 1) (by simpa using hZ)).toSylow hpnd
  let : Unique (Sylow p G) := S.unique_of_normal hZn
  exact Sylow.normal_of_subsingleton P

/-- info: 'Erdos1160.prime_sylow_normal_of_double_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_sylow_normal_of_double_transitive

end Erdos1160

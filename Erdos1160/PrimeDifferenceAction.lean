module

public import Erdos1160.PrimeDegreePolynomial
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Erdos1160.SolvablePrimeAction
public import Erdos1160.SylowCore

@[expose] public section

namespace Erdos1160

open MulAction

private theorem prime_action_stabilizer_card {G X : Type*} [Group G] [MulAction G X]
    [IsPretransitive G X] {p a : ℕ} (hp : p.Prime)
    (hG : Nat.card G = 2 ^ a * p) (hX : Nat.card X = p) (x : X) :
    Nat.card (stabilizer G x) = 2 ^ a := by
  have h := (stabilizer G x).index_mul_card
  rw [index_stabilizer_of_transitive G x, hX, hG, mul_comm (2 ^ a) p] at h
  exact Nat.eq_of_mul_eq_mul_left hp.pos h

/-- A group of order `2^a * p` with a transitive action of degree `p` contains
a regular translation subgroup for a choice of prime-field coordinates. -/
private theorem prime_action_coordinates {G X : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [IsPretransitive G X] {p a : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ a * p) (hX : Nat.card X = p)
    (x : X) (P : Sylow p G) :
    ∃ (e : ZMod p ≃ X) (T : Multiplicative (ZMod p) ≃* P),
      e 0 = x ∧ ∀ u v, (T (Multiplicative.ofAdd u) : G) • e v = e (u + v) := by
  have hp : p.Prime := Fact.out
  have hC := prime_action_stabilizer_card hp hG hX x
  have hP := (sylow_card_index_of_card_eq_two_pow_mul_prime P hp2 hG).1
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdisj : Disjoint (P : Subgroup G) (stabilizer G x) :=
    IsPGroup.disjoint_of_ne p 2 hp2 _ _ P.isPGroup' (IsPGroup.of_card hC)
  let f (g : P) : X := (g : G) • x
  have hf : Function.Injective f := by
    intro g h hh
    have hh' : ((h : G)⁻¹ * (g : G)) • x = x := by
      rw [mul_smul, show (g : G) • x = (h : G) • x from hh, inv_smul_smul]
    have h1 := Subgroup.disjoint_def.mp hdisj
      ((P : Subgroup G).mul_mem ((P : Subgroup G).inv_mem h.property) g.property)
      (mem_stabilizer_iff.mpr hh')
    exact Subtype.ext (inv_mul_eq_one.mp h1).symm
  have hpf : Nat.card P = Nat.card X := hP.trans hX.symm
  let q := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hpf⟩)
  let T : Multiplicative (ZMod p) ≃* P := mulEquivOfPrimeCardEq (by simp) hP
  let e : ZMod p ≃ X := T.toEquiv.trans q
  refine ⟨e, T, ?_, ?_⟩
  · change (T (1 : Multiplicative (ZMod p)) : G) • x = x
    rw [map_one]
    exact one_smul G x
  · intro u v
    change (T (Multiplicative.ofAdd u) : G) • ((T (Multiplicative.ofAdd v) : G) • x) =
      (T (Multiplicative.ofAdd (u + v)) : G) • x
    rw [← mul_smul, ← Subgroup.coe_mul, ← map_mul]
    rfl

private theorem prime_action_has_invariant_differences {G X : Type*}
    [Group G] [Finite X] [MulAction G X] [IsPretransitive G X] {p : ℕ} [Fact p.Prime]
    {x : X} (hnot : ¬ IsMultiplyPretransitive G X 2)
    {P : Sylow p G} (e : ZMod p ≃ X) (T : Multiplicative (ZMod p) ≃* P)
    (he : e 0 = x) (hT : ∀ u v, (T (Multiplicative.ofAdd u) : G) • e v = e (u + v)) :
    ∃ U : Finset (ZMod p), U.Nonempty ∧ 0 ∉ U ∧ U.card < p - 1 ∧
      ∀ (g : G) (u v : ZMod p), u - v ∈ U →
        e.symm (g • e u) - e.symm (g • e v) ∈ U := by
  classical
  let C := stabilizer G x
  let O := orbit C (e 1)
  let V : Set (ZMod p) := e ⁻¹' O
  let U := V.toFinset
  have hmem (z : ZMod p) : z ∈ U ↔ ∃ c : C, (c : G) • e 1 = e z := by
    simp only [U, V, O, Set.mem_toFinset, Set.mem_preimage, mem_orbit_iff, Subgroup.smul_def]
  have h0 : 0 ∉ U := by
    rintro hz
    obtain ⟨c, hc⟩ := (hmem 0).mp hz
    have hc0 : (c : G) • e 0 = e 0 := by rw [he]; exact c.property
    exact one_ne_zero (e.injective ((MulAction.injective (c : G)) (hc.trans hc0.symm)))
  have hsub : U ⊆ Finset.univ.erase 0 := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨fun h => h0 (h ▸ hz), Finset.mem_univ _⟩
  have hfull : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hsmall : U.card < p - 1 := by
    have hle := (Finset.card_le_card hsub).trans_eq hfull
    refine lt_of_le_of_ne hle ?_
    intro h
    have hU := Finset.eq_of_subset_of_card_le hsub (hfull.trans h.symm).le
    let Y := SubMulAction.ofStabilizer G x
    let y₀ : Y := ⟨e 1, (SubMulAction.mem_ofStabilizer_iff G x).mpr
      (fun hy => one_ne_zero (e.injective (hy.trans he.symm)))⟩
    have hOrb (y : Y) : ∃ c : C, c • y₀ = y := by
      have hne : e.symm (y : X) ≠ 0 := by
        intro hz
        have hy : (y : X) ≠ x := y.property
        exact hy ((e.apply_symm_apply (y : X)).symm.trans ((congrArg e hz).trans he))
      obtain ⟨c, hc⟩ := (hmem _).mp (hU.symm ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      exact ⟨c, Subtype.ext (hc.trans (e.apply_symm_apply _))⟩
    let : IsPretransitive C Y := ⟨fun y z => by
      obtain ⟨u, hu⟩ := hOrb y
      obtain ⟨v, hv⟩ := hOrb z
      exact ⟨v * u⁻¹, by rw [mul_smul, ← hu, inv_smul_smul, hv]⟩⟩
    exact hnot ((SubMulAction.ofStabilizer.isMultiplyPretransitive (a := x) (n := 1)).mpr
      (is_one_pretransitive_iff.mpr inferInstance))
  refine ⟨U, ⟨1, (hmem 1).mpr ⟨1, one_smul G _⟩⟩, h0, hsmall, ?_⟩
  intro g u v huv
  obtain ⟨c, hc⟩ := (hmem _).mp huv
  let w := e.symm (g • e v)
  let z := e.symm (g • e u)
  let t : G := (T (Multiplicative.ofAdd (-w)) : G) *
    (g * ((T (Multiplicative.ofAdd v) : G) * (c : G)))
  have hw : g • e v = e w := (e.apply_symm_apply _).symm
  have hz : g • e u = e z := (e.apply_symm_apply _).symm
  have hc0 : (c : G) • e 0 = e 0 := by rw [he]; exact c.property
  have htc : t ∈ C := by
    change t • x = x
    rw [← he]
    simp only [t, mul_smul, hc0, hT, add_zero, hw, neg_add_cancel]
  apply (hmem _).mpr
  refine ⟨⟨t, htc⟩, ?_⟩
  change t • e 1 = e (z - w)
  have hvu : v + (u - v) = u := by abel
  simp only [t, mul_smul, hc, hT, hvu, hz, ← sub_eq_neg_add]

/-- The odd Sylow subgroup is normal in a faithful transitive prime-degree action
when the stabilizer cannot be transitive on the remaining points. -/
theorem prime_sylow_normal_of_not_two_pretransitive
    {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [IsPretransitive G X] {p a : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ a * p) (hX : Nat.card X = p)
    (hnot : ¬ IsMultiplyPretransitive G X 2)
    (x : X) (P : Sylow p G) : (P : Subgroup G).Normal := by
  obtain ⟨e, T, he, hT⟩ := prime_action_coordinates hp2 hG hX x P
  obtain ⟨U, hne, h0, hsmall, hdiff⟩ := prime_action_has_invariant_differences hnot e T he hT
  constructor
  intro y hy g
  let r : Equiv.Perm (ZMod p) := (e.trans (toPerm g)).trans e.symm
  have hr (v : ZMod p) : r v = e.symm (g • e v) := rfl
  obtain ⟨s, b, hab⟩ := affine_of_preserved_differences U r hne h0 hsmall (by simpa only [hr] using hdiff g)
  let v : ZMod p := (T.symm ⟨y, hy⟩).toAdd
  have hyv : (T (Multiplicative.ofAdd v) : G) = y :=
    congrArg Subtype.val (T.apply_symm_apply ⟨y, hy⟩)
  let z : G := (T (Multiplicative.ofAdd (s * v)) : G)
  have hgz : g * y = z * g := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro k
    obtain ⟨w, rfl⟩ := e.surjective k
    have hge (u : ZMod p) : g • e u = e (s * u + b) := by
      rw [← hab, hr, e.apply_symm_apply]
    rw [mul_smul, ← hyv, hT, hge, mul_smul, hge, hT]
    congr 1
    ring
  change g * y * g⁻¹ ∈ (P : Subgroup G)
  rw [hgz, mul_assoc, mul_inv_cancel, mul_one]
  exact (T (Multiplicative.ofAdd (s * v))).property

/-- A faithful transitive prime-degree action is affine when the two-part of the
group order is not divisible by `p - 1`. -/
theorem prime_sylow_normal_of_not_dvd
    {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [IsPretransitive G X] {p a : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ a * p) (hX : Nat.card X = p)
    (hdiv : ¬ (p - 1) ∣ 2 ^ a) (x : X) (P : Sylow p G) : (P : Subgroup G).Normal := by
  have hp : p.Prime := Fact.out
  apply prime_sylow_normal_of_not_two_pretransitive hp2 hG hX _ x P
  intro htwo
  let C := stabilizer G x
  let Y := SubMulAction.ofStabilizer G x
  let : IsPretransitive C Y := is_one_pretransitive_iff.mp
    ((SubMulAction.ofStabilizer.isMultiplyPretransitive (a := x) (n := 1)).mp htwo)
  have hY : Nat.card Y = p - 1 := (SubMulAction.nat_card_ofStabilizer_eq G x).trans
    (congrArg (· - 1) hX)
  have hYpos : 0 < Nat.card Y := by rw [hY]; exact Nat.sub_pos_of_lt hp.one_lt
  let : Nonempty Y := Finite.card_pos_iff.mp hYpos
  let y : Y := Classical.choice inferInstance
  have hi := (index_stabilizer_of_transitive C y).trans hY
  exact hdiv (hi ▸ (prime_action_stabilizer_card hp hG hX x ▸ (stabilizer C y).index_dvd_card))

private theorem prime_core_quotient_and_solvable_of_not_dvd
    {G : Type*} [Group G] [Finite G] {p a : ℕ} [Fact p.Prime] [Fact (Nat.Prime 2)]
    (P : Sylow 2 G) (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ a * p)
    (hdiv : ¬ (p - 1) ∣ 2 ^ a) :
    (∃ b ≤ a, Nat.card (G ⧸ P.normalCore) = 2 ^ b * p ∧ 2 ^ b ∣ p - 1) ∧
      Group.IsSolvable G := by
  have hp : p.Prime := Fact.out
  have hodd := (hp.odd_of_ne_two hp2).not_two_dvd_nat
  let H := (P : Subgroup G)
  let X := G ⧸ H
  let Q := G ⧸ H.normalCore
  let : MulAction Q X := MulAction.compHom X (coreQuotientAction H)
  let : FaithfulSMul Q X := ⟨fun h => coreQuotientAction_injective H (Equiv.ext h)⟩
  let : IsPretransitive Q X := ⟨fun x y => by
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    exact ⟨QuotientGroup.mk' H.normalCore g, hg⟩⟩
  have hindex := (sylow_card_index_of_card_eq_prime_pow_mul P hG hodd).2
  have hX : Nat.card X = p := H.index_eq_card.symm.trans hindex
  obtain ⟨b, hb, hQ, _⟩ := exists_card_sylow_core_quotient P hG hodd
  have hdivQ : ¬ (p - 1) ∣ 2 ^ b := fun hd => hdiv (hd.trans (Nat.pow_dvd_pow 2 hb))
  let x : X := QuotientGroup.mk (1 : G)
  let N : Sylow p Q := default
  let : (N : Subgroup Q).Normal :=
    prime_sylow_normal_of_not_dvd hp2 hQ hX hdivQ x N
  let : Group.IsSolvable Q := isSolvable_of_normal_sylow_of_index_eq_prime_pow N
    (sylow_card_index_of_card_eq_two_pow_mul_prime N hp2 hQ).2
  obtain ⟨_, _, _, _, hqd⟩ := normal_cyclic_complement_and_order_of_solvable_prime_degree
    (G := Q) x hp hX
  rw [hQ, mul_comm (2 ^ b) p, Nat.mul_dvd_mul_iff_left hp.pos] at hqd
  exact ⟨⟨b, hb, hQ, hqd⟩, (isSolvable_iff_sylow_core_quotient P).mpr inferInstance⟩

/-- The Sylow-two core quotient has order dividing `p * (p - 1)` when the odd
part is prime and `p - 1` does not divide the original two-part. -/
theorem prime_sylow_two_core_quotient_of_not_dvd
    {G : Type*} [Group G] [Finite G] {p a : ℕ} [Fact p.Prime] [Fact (Nat.Prime 2)]
    (P : Sylow 2 G) (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ a * p)
    (hdiv : ¬ (p - 1) ∣ 2 ^ a) :
    ∃ b ≤ a, Nat.card (G ⧸ P.normalCore) = 2 ^ b * p ∧ 2 ^ b ∣ p - 1 :=
  (prime_core_quotient_and_solvable_of_not_dvd P hp2 hG hdiv).1

/-- A group with odd prime part `p` is solvable when `p - 1` does not divide
its two-part. -/
theorem isSolvable_of_card_two_pow_mul_prime_of_not_dvd
    {G : Type*} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hG : Nat.card G = 2 ^ a * p) (hnd : ¬ (p - 1) ∣ 2 ^ a) : Group.IsSolvable G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  exact (prime_core_quotient_and_solvable_of_not_dvd P hp2 hG hnd).2

/-- For a prime odd part greater than five and congruent to five modulo eight,
the Sylow-two core quotient has order among
`p`, `2 * p`, and `4 * p`. -/
theorem prime_sylow_two_core_quotient_le_four_of_five_mod_eight
    {G : Type*} [Group G] [Finite G] {p a : ℕ} [Fact p.Prime] [Fact (Nat.Prime 2)]
    (P : Sylow 2 G) (hp5 : 5 < p) (hp8 : p % 8 = 5) (hG : Nat.card G = 2 ^ a * p) :
    ∃ b ≤ 2, Nat.card (G ⧸ P.normalCore) = 2 ^ b * p := by
  have hnd : ¬ 8 ∣ p - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have htwo {b : ℕ} (hb : 2 ^ b ∣ p - 1) : b ≤ 2 := by
    by_contra! h
    exact hnd ((Nat.pow_dvd_pow 2 (show 3 ≤ b by omega)).trans hb)
  have hdiv : ¬ (p - 1) ∣ 2 ^ a := by
    intro h
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
    have hb2 := htwo (show 2 ^ b ∣ p - 1 by rw [hb])
    have hp4 : p - 1 ≤ 4 := by
      rw [hb]
      exact Nat.pow_le_pow_right (by decide) hb2
    omega
  obtain ⟨b, _, hb, hd⟩ := prime_sylow_two_core_quotient_of_not_dvd
    P (by omega) hG hdiv
  exact ⟨b, htwo hd, hb⟩

/-- info: 'Erdos1160.prime_sylow_normal_of_not_two_pretransitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_sylow_normal_of_not_two_pretransitive

/-- info: 'Erdos1160.prime_sylow_normal_of_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_sylow_normal_of_not_dvd

/-- info: 'Erdos1160.prime_sylow_two_core_quotient_of_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_sylow_two_core_quotient_of_not_dvd

/-- info: 'Erdos1160.prime_sylow_two_core_quotient_le_four_of_five_mod_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_sylow_two_core_quotient_le_four_of_five_mod_eight

/-- info: 'Erdos1160.isSolvable_of_card_two_pow_mul_prime_of_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isSolvable_of_card_two_pow_mul_prime_of_not_dvd

end Erdos1160

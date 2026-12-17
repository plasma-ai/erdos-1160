module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.OddParts

/-!
# Recovering dyadic classes at orders with odd part three

Each nontrivial 2-group has a quotient of order two. The trivial action and the
action through this quotient give two extensions of the cyclic group of order
three. Their Sylow two-subgroups recover the original group, and normality of
that subgroup distinguishes the two actions.
-/

@[expose] public section

open CategoryTheory Finset SemidirectProduct

namespace Erdos1160

private theorem card_cyclic_three : Nat.card (CyclicPrime 3) = 3 := by
  simp [CyclicPrime]

private theorem card_aut_cyclic_three : Nat.card (MulAut (CyclicPrime 3)) = 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsCyclic (CyclicPrime 3) := isCyclic_of_prime_card card_cyclic_three
  rw [IsCyclic.card_mulAut, card_cyclic_three, Nat.totient_prime Nat.prime_three]

private theorem exists_nontrivial_three_action {P : Type} [Group P] [Finite P]
    {a : ℕ} (ha : 0 < a) (hP : Nat.card P = 2 ^ a) :
    ∃ φ : P →* MulAut (CyclicPrime 3), φ ≠ 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hgt : 1 < Nat.card P := hP.symm ▸ one_lt_pow₀ (by decide : 1 < (2 : ℕ)) ha.ne'
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hgt
  have hp : IsPGroup 2 P := IsPGroup.of_card hP
  let : Group.IsNilpotent P := hp.isNilpotent
  obtain ⟨M, hM, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup P)).resolve_left bot_ne_top
  have hi : M.index = 2 := hp.isCoatom_iff_index_eq_prime.mp hM
  let : M.Normal := Subgroup.normal_of_index_eq_two hi
  let e : (P ⧸ M) ≃* MulAut (CyclicPrime 3) :=
    mulEquivOfPrimeCardEq (M.index_eq_card.symm.trans hi) card_aut_cyclic_three
  let φ := e.toMonoidHom.comp (QuotientGroup.mk' M)
  have hsurj : Function.Surjective φ := e.surjective.comp (QuotientGroup.mk'_surjective M)
  let : Nontrivial (MulAut (CyclicPrime 3)) :=
    Finite.one_lt_card_iff_nontrivial.mp (card_aut_cyclic_three.symm ▸ (by decide : 1 < 2))
  obtain ⟨u, hu⟩ := exists_ne (1 : MulAut (CyclicPrime 3))
  obtain ⟨x, hx⟩ := hsurj u
  refine ⟨φ, ?_⟩
  intro h
  exact hu (hx.symm.trans (by rw [h]; rfl))

private theorem finite_three_semidirect {P : Type} [Group P] [Finite P]
    (φ : P →* MulAut (CyclicPrime 3)) : Finite (CyclicPrime 3 ⋊[φ] P) :=
  Finite.of_equiv (CyclicPrime 3 × P) SemidirectProduct.equivProd.symm

attribute [local instance] finite_three_semidirect

private theorem card_three_semidirect {P : Type} [Group P]
    (φ : P →* MulAut (CyclicPrime 3)) : Nat.card (CyclicPrime 3 ⋊[φ] P) = 3 * Nat.card P := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, card_cyclic_three]

private theorem hasNormalThree_of_three_semidirect {P : Type} [Group P] [Finite P]
    (φ : P →* MulAut (CyclicPrime 3)) :
    HasNormalPrime 3 (FiniteGrp.of (CyclicPrime 3 ⋊[φ] P)) := by
  let f : CyclicPrime 3 →* CyclicPrime 3 ⋊[φ] P := inl
  refine ⟨f.range, ?_, (Nat.card_congr (MonoidHom.ofInjective inl_injective).symm.toEquiv).trans
    card_cyclic_three⟩
  change (inl : CyclicPrime 3 →* CyclicPrime 3 ⋊[φ] P).range.Normal
  rw [range_inl_eq_ker_rightHom]
  exact MonoidHom.normal_ker _

private noncomputable def inrSylow {P : Type} [Group P] {a : ℕ}
    (hP : Nat.card P = 2 ^ a) (φ : P →* MulAut (CyclicPrime 3)) [Fact (Nat.Prime 2)] :
    Sylow 2 (CyclicPrime 3 ⋊[φ] P) := by
  let H := (inr : P →* CyclicPrime 3 ⋊[φ] P).range
  have hc : Nat.card H = 2 ^ a :=
    (Nat.card_congr (MonoidHom.ofInjective inr_injective).symm.toEquiv).trans hP
  have hi : H.index = 3 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a)
    rw [← hc, H.card_mul_index, card_three_semidirect, hc, hP, mul_comm]
  exact (IsPGroup.of_card hc).toSylow (by rw [hi]; decide)

private theorem inrSylow_coe {P : Type} [Group P] {a : ℕ}
    (hP : Nat.card P = 2 ^ a) (φ : P →* MulAut (CyclicPrime 3)) [Fact (Nat.Prime 2)] :
    (inrSylow hP φ : Subgroup (CyclicPrime 3 ⋊[φ] P)) =
      (inr : P →* CyclicPrime 3 ⋊[φ] P).range := rfl

private theorem hasNormalSylowTwo_iff_trivial_action {P : Type} [Group P] [Finite P]
    {a : ℕ} (hP : Nat.card P = 2 ^ a) (φ : P →* MulAut (CyclicPrime 3)) :
    HasNormalSylowTwo (FiniteGrp.of (CyclicPrime 3 ⋊[φ] P)) ↔ φ = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨Q, hQ⟩
    change Sylow 2 (CyclicPrime 3 ⋊[φ] P) at Q
    let : Unique (Sylow 2 (CyclicPrime 3 ⋊[φ] P)) := Q.unique_of_normal hQ
    have hN : ((inr : P →* CyclicPrime 3 ⋊[φ] P).range).Normal := by
      rw [← inrSylow_coe hP φ, Subsingleton.elim (inrSylow hP φ) Q]
      exact hQ
    ext p z
    let x : CyclicPrime 3 ⋊[φ] P := inl z⁻¹
    have hmem : (inr p : CyclicPrime 3 ⋊[φ] P) ∈ (inr : P →* CyclicPrime 3 ⋊[φ] P).range :=
      ⟨p, rfl⟩
    have hm := hN.conj_mem (inr p) hmem x
    obtain ⟨q, hq⟩ := hm
    have hleft := congrArg SemidirectProduct.left hq
    have he : z⁻¹ * φ p z = 1 := by
      simpa [x] using hleft.symm
    exact (eq_of_inv_mul_eq_one he).symm
  · rintro rfl
    refine ⟨inrSylow hP 1, ?_⟩
    rw [inrSylow_coe]
    let l : (CyclicPrime 3 ⋊[(1 : P →* MulAut (CyclicPrime 3))] P) →* CyclicPrime 3 :=
      { toFun := SemidirectProduct.left
        map_one' := rfl
        map_mul' := fun x y => by simp }
    have h : (inr : P →* CyclicPrime 3 ⋊[(1 : P →* MulAut (CyclicPrime 3))] P).range = l.ker := by
      ext x
      rw [MonoidHom.mem_range, MonoidHom.mem_ker]
      change (∃ p : P, inr p = x) ↔ x.left = 1
      constructor
      · rintro ⟨p, rfl⟩
        rfl
      · intro hx
        exact ⟨x.right, SemidirectProduct.ext hx.symm rfl⟩
    rw [h]
    exact MonoidHom.normal_ker l

private theorem hasNormalSylowTwo_iff_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) :
    HasNormalSylowTwo G ↔ HasNormalSylowTwo H := by
  constructor
  · rintro ⟨Q, hQ⟩
    exact ⟨Q.mapSurjective e.surjective, hQ.map e.toMonoidHom e.surjective⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨Q.mapSurjective e.symm.surjective, hQ.map e.symm.toMonoidHom e.symm.surjective⟩

private theorem equiv_of_three_semidirect_equiv {P Q : Type} [Group P] [Finite P] [Group Q]
    [Finite Q] {a : ℕ} (hP : Nat.card P = 2 ^ a) (hQ : Nat.card Q = 2 ^ a)
    {φ : P →* MulAut (CyclicPrime 3)} {ψ : Q →* MulAut (CyclicPrime 3)}
    (e : (CyclicPrime 3 ⋊[φ] P) ≃* (CyclicPrime 3 ⋊[ψ] Q)) : Nonempty (P ≃* Q) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := inrSylow hP φ
  let T := inrSylow hQ ψ
  let f : P ≃* S := MonoidHom.ofInjective inr_injective
  let g : Q ≃* T := MonoidHom.ofInjective inr_injective
  let u : S ≃* S.mapSurjective e.surjective := e.subgroupMap S
  exact ⟨f.trans (u.trans ((S.mapSurjective e.surjective).equiv T |>.trans g.symm))⟩

/-- Each nontrivial 2-group class gives two distinct classes of order
three times its order with a normal Sylow three subgroup. -/
theorem two_mul_g_two_pow_le_normal_three_classes {a : ℕ} (ha : 0 < a) :
    2 * g (2 ^ a) ≤ gWith (HasNormalPrime 3) (3 * 2 ^ a) := by
  classical
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ a}
  let : Finite X := (classes_finite (2 ^ a)).to_subtype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hp (x : X) : Nat.card (P x) = 2 ^ a := x.property.choose_spec.1
  have hclass (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  choose φ hφ using fun x : X => exists_nontrivial_three_action ha (hp x)
  let act (x : X) (b : Bool) : P x →* MulAut (CyclicPrime 3) := if b then φ x else 1
  have hact (x : X) (b : Bool) : act x b = 1 ↔ b = false := by
    cases b <;> simp [act, hφ x]
  let code (z : X × Bool) := cls (FiniteGrp.of (CyclicPrime 3 ⋊[act z.1 z.2] (P z.1)))
  have hinj : Function.Injective code := by
    rintro ⟨x, b⟩ ⟨y, c⟩ h
    obtain ⟨e⟩ := (cls_eq_iff _ _).mp h
    have hxy : x = y := by
      apply Subtype.ext
      rw [← hclass x, ← hclass y]
      exact (cls_eq_iff _ _).mpr (equiv_of_three_semidirect_equiv (hp x) (hp y) e)
    have hbc : b = c := by
      have hN := hasNormalSylowTwo_iff_mulEquiv e
      rw [hasNormalSylowTwo_iff_trivial_action (hp x), hasNormalSylowTwo_iff_trivial_action (hp y),
        hact, hact] at hN
      cases b <;> cases c <;> simp_all
    exact Prod.ext hxy hbc
  have hsub : Set.range code ⊆ classesWith (HasNormalPrime 3) (3 * 2 ^ a) := by
    rintro _ ⟨⟨x, b⟩, rfl⟩
    exact ⟨FiniteGrp.of (CyclicPrime 3 ⋊[act x b] (P x)),
      ⟨(card_three_semidirect _).trans (congrArg (3 * ·) (hp x)),
        hasNormalThree_of_three_semidirect (act x b)⟩, rfl⟩
  calc
    2 * g (2 ^ a) = Nat.card (X × Bool) := by
      rw [Nat.card_prod, Nat.card_coe_set_eq, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; decide, mul_comm]
      rfl
    _ = (Set.range code).ncard := (Set.ncard_range_of_injective hinj).symm
    _ ≤ gWith (HasNormalPrime 3) (3 * 2 ^ a) := Set.ncard_le_ncard hsub (classesWith_finite _ _)

/-- Each nontrivial 2-group class gives at least two classes of order three times its order. -/
theorem two_mul_g_two_pow_le_g_three_mul_two_pow {a : ℕ} (ha : 0 < a) :
    2 * g (2 ^ a) ≤ g (3 * 2 ^ a) :=
  (two_mul_g_two_pow_le_normal_three_classes ha).trans
    (Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite _))

/-- The positive dyadic orders below the last dyadic order are charged twice
to the normal Sylow three classes below the given power of two. -/
theorem two_mul_sum_positive_powers_le_normal_three_classes (m : ℕ) :
    2 * (∑ a ∈ Ico 1 (m - 1), g (2 ^ a)) ≤
      ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, gWith (HasNormalPrime 3) n := by
  classical
  let f (a : ℕ) := 3 * 2 ^ a
  have hf : Function.Injective f := fun a b h =>
    Nat.pow_right_injective (by decide : 1 < 2) (Nat.mul_left_cancel (by decide : 0 < 3) h)
  have hsub : (Ico 1 (m - 1)).image f ⊆ {n ∈ Ico 1 (2 ^ m) | oddPart n = 3} := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
    have ham := (mem_Ico.mp ha).2
    have hpos : 0 < f a := by dsimp [f]; positivity
    have hlt : f a < 2 ^ (a + 2) := by
      change 3 * 2 ^ a < 2 ^ (a + 2)
      rw [pow_add, mul_comm (2 ^ a)]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos a)
    have hnlt : f a < 2 ^ m :=
      hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hpos, hnlt⟩, ?_⟩
    change oddPart (3 * 2 ^ a) = 3
    rw [mul_comm, oddPart, Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two (by decide)]
  calc
    _ = ∑ a ∈ Ico 1 (m - 1), 2 * g (2 ^ a) := by rw [Finset.mul_sum]
    _ ≤ ∑ a ∈ Ico 1 (m - 1), gWith (HasNormalPrime 3) (f a) :=
      sum_le_sum fun a ha => two_mul_g_two_pow_le_normal_three_classes (mem_Ico.mp ha).1
    _ = ∑ n ∈ (Ico 1 (m - 1)).image f, gWith (HasNormalPrime 3) n :=
      (sum_image fun _ _ _ _ h => hf h).symm
    _ ≤ _ := sum_le_sum_of_subset hsub

/-- After reserving the last dyadic order and order one, the other dyadic
contribution is bounded by half the normal Sylow three count. -/
theorem two_mul_cumulative_le_of_normal_three {m : ℕ} (hm : 2 ≤ m) :
    2 * (∑ n ∈ Ico 1 (2 ^ m), g n) ≤
      2 * g (2 ^ (m - 1)) + 2 * g 1 +
        2 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n) +
        (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, gWith (HasNormalPrime 3) n) := by
  have hsplit : ∑ n ∈ Ico 1 (2 ^ m), g n = ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 1, g n +
      ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hpow := sum_oddPart_one_le g m
  have hrange : (∑ a ∈ range m, g (2 ^ a)) =
      g 1 + (∑ a ∈ Ico 1 (m - 1), g (2 ^ a)) + g (2 ^ (m - 1)) := by
    calc
      _ = ∑ a ∈ range ((m - 1) + 1), g (2 ^ a) := by rw [show (m - 1) + 1 = m by omega]
      _ = _ := by
        rw [sum_range_succ, sum_range_eq_add_Ico _ (by omega : 0 < m - 1), pow_zero]
  rw [hrange] at hpow
  have hcarry := two_mul_sum_positive_powers_le_normal_three_classes m
  omega

end Erdos1160

/-- info: 'Erdos1160.two_mul_g_two_pow_le_normal_three_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.two_mul_g_two_pow_le_normal_three_classes

/-- info: 'Erdos1160.two_mul_sum_positive_powers_le_normal_three_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.two_mul_sum_positive_powers_le_normal_three_classes

/-- info: 'Erdos1160.two_mul_cumulative_le_of_normal_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.two_mul_cumulative_le_of_normal_three

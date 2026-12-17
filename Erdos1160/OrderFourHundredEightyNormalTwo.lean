module

public import Erdos1160.BinaryFrattiniOddActions
public import Erdos1160.OrderNinetySixNormalThree
public import Erdos1160.SplitActionCount
import all Erdos1160.OddFifteenActionCover
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Normal Sylow two counts at order 480

The normal Sylow subgroup has order 32. Its cyclic complement has order 15.
Conjugating the order-three and order-five actions into Sylow subgroups
restricts each kernel class to 45 action representatives.
-/

@[expose] public section

namespace Erdos1160

private theorem card_sylow_mulAut_le_of_binary_rank_at_most_five
    {N : Type} [Group N] [Finite N] {a p : ℕ}
    (hN : Nat.card N = 2 ^ a) (ha : a ≤ 5) (hp : p = 3 ∨ p = 5)
    [Fact p.Prime] (S : Sylow p (MulAut N)) : Nat.card S ≤ if p = 3 then 9 else 5 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp2 : p ≠ 2 := by rcases hp with rfl | rfl <;> decide
  have hP : IsPGroup 2 N := IsPGroup.of_card hN
  have hdiv := (frattini N).card_quotient_dvd_card
  rw [card_frattini_quotient_two_pow_rank hP, hN] at hdiv
  have hRank := ((Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv).trans ha
  have hp' : p.Prime := Fact.out
  have hS := Nat.le_of_dvd (pow_pos hp'.pos _)
    (card_sylow_mulAut_dvd_gl_prime_part hp2 hP S)
  refine hS.trans ?_
  generalize Group.rank N = d at hRank ⊢
  rcases hp with rfl | rfl <;> interval_cases d <;> decide +kernel

/-- An action of a group of order fifteen on a 2-group of order at most 32
can be conjugated into a family of at most 45 fixed actions. -/
theorem exists_fifteen_action_cover_of_small_binary_kernel
    {N H : Type} [Group N] [Finite N] [Group H] [Finite H]
    {a : ℕ} (hN : Nat.card N = 2 ^ a) (ha : a ≤ 5) (hH : Nat.card H = 15) :
    ∃ A : (H →* MulAut N) → Prop, Nat.card {f // A f} ≤ 45 ∧
      ∀ f, ∃ e : MulAut N, A ((MulAut.conj e).toMonoidHom.comp f) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let M := MulAut N
  let : Finite M := Finite.of_injective (fun a : M => (a : N → N))
    DFunLike.coe_injective
  let : IsCyclic H := isCyclic_of_card_fifteen hH
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 3
    (by rw [hH]; decide)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 5
    (by rw [hH]; decide)
  have hgen : Subgroup.closure ({x, y} : Set H) = ⊤ := by
    let L := Subgroup.closure ({x, y} : Set H)
    have hxL : Subgroup.zpowers x ≤ L :=
      Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    have hyL : Subgroup.zpowers y ≤ L :=
      Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    have hd := Nat.lcm_dvd (Subgroup.card_dvd_of_le hxL) (Subgroup.card_dvd_of_le hyL)
    rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy] at hd
    apply Subgroup.eq_top_of_le_card L
    rw [hH]
    exact Nat.le_of_dvd (Nat.card_pos (α := L)) (show 15 ∣ Nat.card L from hd)
  have hx₃ : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
  have hy₅ : y ^ 5 = 1 := hy ▸ pow_orderOf_eq_one y
  let R : Sylow 3 M := Classical.choice Sylow.nonempty
  let C (r : R) := Subgroup.centralizer ({(r : M)} : Set M)
  let T (r : R) : Sylow 5 (C r) := Classical.choice Sylow.nonempty
  let A (f : H →* M) : Prop :=
    ∃ (r : R) (t : T r), f x = (r : M) ∧ f y = ((t : C r) : M)
  refine ⟨A, ?_, ?_⟩
  · let X := {f // A f}
    let code (f : X) : Σ r : R, T r := ⟨f.property.choose, f.property.choose_spec.choose⟩
    have hcode : Function.Injective code := by
      intro f g h
      apply Subtype.ext
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro z hz
      rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
      · simpa only [code, ← f.property.choose_spec.choose_spec.1,
          ← g.property.choose_spec.choose_spec.1] using
          congrArg (fun u : Σ r : R, T r => (u.1 : M)) h
      · simpa only [code, ← f.property.choose_spec.choose_spec.2,
          ← g.property.choose_spec.choose_spec.2] using
          congrArg (fun u : Σ r : R, T r => ((u.2 : C u.1) : M)) h
    have hR : Nat.card R ≤ 9 :=
      card_sylow_mulAut_le_of_binary_rank_at_most_five hN ha (Or.inl rfl) R
    have hT (r : R) : Nat.card (T r) ≤ 5 := by
      obtain ⟨S, hS⟩ := ((T r).isPGroup'.map (C r).subtype).exists_le_sylow
      have he : Nat.card ((T r : Subgroup (C r)).map (C r).subtype) = Nat.card (T r) :=
        Nat.card_congr ((T r : Subgroup (C r)).equivMapOfInjective (C r).subtype
          Subtype.val_injective).toEquiv.symm
      have hS₅ : Nat.card S ≤ 5 :=
        card_sylow_mulAut_le_of_binary_rank_at_most_five hN ha (Or.inr rfl) S
      exact he ▸ (Subgroup.card_le_of_le hS).trans hS₅
    let : Fintype R := Fintype.ofFinite R
    calc
      Nat.card X ≤ Nat.card (Σ r : R, T r) := Nat.card_le_card_of_injective code hcode
      _ = ∑ r : R, Nat.card (T r) := Nat.card_sigma
      _ ≤ ∑ _r : R, 5 := Finset.sum_le_sum fun r _ => hT r
      _ ≤ 45 := by
        simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
          Fintype.card_eq_nat_card] using Nat.mul_le_mul_right 5 hR
  · intro f
    obtain ⟨a, ha⟩ := exists_conj_mem_sylow_of_pow_eq_one R
      (x := f x) (by rw [← map_pow, hx₃, map_one])
    let f₀ := (MulAut.conj a).toMonoidHom.comp f
    let r : R := ⟨f₀ x, ha⟩
    have hcomm : f₀ x * f₀ y = f₀ y * f₀ x := by
      rw [← map_mul, ← map_mul, mul_comm' x y]
    let z : C r := ⟨f₀ y, Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm⟩
    have hz : z ^ 5 = 1 := Subtype.ext (by change (f₀ y) ^ 5 = 1; rw [← map_pow, hy₅, map_one])
    obtain ⟨c, hc⟩ := exists_conj_mem_sylow_of_pow_eq_one (T r) hz
    let t : T r := ⟨MulAut.conj c z, hc⟩
    refine ⟨(c : M) * a, r, t, ?_, ?_⟩
    · have hc' : (c : M) * f₀ x = f₀ x * (c : M) :=
        Subgroup.mem_centralizer_singleton_iff.mp c.property
      change MulAut.conj ((c : M) * a) (f x) = f₀ x
      rw [map_mul, MulAut.mul_apply]
      change (c : M) * f₀ x * (c : M)⁻¹ = f₀ x
      rw [hc', mul_assoc, mul_inv_cancel, mul_one]
    · change MulAut.conj ((c : M) * a) (f y) = (c : M) * f₀ y * (c : M)⁻¹
      rw [map_mul, MulAut.mul_apply]
      rfl

private abbrev Order480Complement := FiniteGrp.of (Multiplicative (ZMod 15))

private theorem card_order480Complement : Nat.card Order480Complement = 15 := by
  change Nat.card (Multiplicative (ZMod 15)) = 15
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- At most 4275 isomorphism classes of groups of order 480 have a normal
Sylow 2-subgroup. -/
theorem normal_sylow_two_four_hundred_eighty_classes_le :
    gWith HasNormalSylowTwo 480 ≤ 4275 := by
  let P (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧
    HasSplitPresentation N Order480Complement E
  have hcover : classesWith HasNormalSylowTwo 480 ⊆ classesWith P 480 := by
    rintro _ ⟨G, ⟨hG, S, hS⟩, rfl⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : (S : Subgroup G).Normal := hS
    have hcard : Nat.card S = 32 ∧ S.index = 15 :=
      sylow_card_index_of_card_eq_prime_pow_mul S (a := 5) (k := 15) hG (by decide)
    have hcop : Nat.Coprime (Nat.card S) S.index := by rw [hcard.1, hcard.2]; decide
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hKcard : Nat.card K = 15 := hK.symm.index_eq_card.symm.trans hcard.2
    let : IsCyclic K := isCyclic_of_card_fifteen hKcard
    let B := Multiplicative (ZMod 15)
    let : IsCyclic B := inferInstanceAs (IsCyclic (Multiplicative (ZMod 15)))
    let e : K ≃* B := mulEquivOfCyclicCardEq (hKcard.trans card_order480Complement.symm)
    obtain ⟨φ, hφ⟩ : ∃ φ : B →* MulAut S, Nonempty (G ≃* S ⋊[φ] B) :=
      ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hK).symm.trans
        (SemidirectProduct.congr' (MulEquiv.refl S) e)⟩⟩
    exact ⟨G, ⟨hG, FiniteGrp.of S, hcard.1, φ, hφ⟩, rfl⟩
  have hbound : ∀ N : FiniteGrp.{0}, Nat.card N = 32 →
      gWith (HasSplitPresentation N Order480Complement) 480 ≤ 45 := by
    intro N hN
    obtain ⟨A, hA, hrep⟩ := exists_fifteen_action_cover_of_small_binary_kernel
      (a := 5) hN (by decide) card_order480Complement
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let : Finite (Order480Complement →* MulAut N) := Finite.of_injective
      (fun f : Order480Complement →* MulAut N => (f : Order480Complement → MulAut N))
      DFunLike.coe_injective
    apply gWith_split_le_of_representatives N Order480Complement 480 45
    refine ⟨{f // A f}, inferInstance, Subtype.val, hA, ?_⟩
    intro φ
    obtain ⟨e, he⟩ := hrep φ
    exact ⟨⟨_, he⟩, ⟨SemidirectProduct.congr' e (MulEquiv.refl Order480Complement)⟩⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    ((gWith_split_le_of_fixed_complement_bound Order480Complement 32 480 45 hbound).trans
      (Nat.mul_le_mul_right 45 g_thirty_two_le_ninety_five))

end Erdos1160

/-- info: 'Erdos1160.exists_fifteen_action_cover_of_small_binary_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_fifteen_action_cover_of_small_binary_kernel

/-- info: 'Erdos1160.normal_sylow_two_four_hundred_eighty_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_four_hundred_eighty_classes_le

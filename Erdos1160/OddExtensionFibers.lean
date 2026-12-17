module

public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.OddOrderRecurrence
public import Erdos1160.SolvableNormalElementary

/-!
# Summing elementary abelian extension counts

The quotient isomorphism class and the elementary abelian kernel order
supply the two choices in the solvable odd-order recurrence. The upper
bound on each fixed-quotient fiber is the group-theoretic input here.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The multiplicative group of an elementary abelian coordinate space. -/
abbrev ElementaryAbelianCoordinates (p r : ℕ) := Multiplicative (Fin r → ZMod p)

/-- The extension count needed for each fixed solvable odd-order quotient. -/
def OddElementaryExtensionBound : Prop :=
  ∀ (p r : ℕ) (Q : FiniteGrp.{0}), p.Prime → p ≠ 2 → 0 < r →
    Odd (Nat.card Q) → Group.IsSolvable Q →
      (gWith (fun E => Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q))
        (p ^ r * Nat.card Q) : ℝ) ≤ (2 : ℝ) ^ oddOrderExtensionCost (Nat.card Q) p r

private theorem gWith_le_sum_of_cover {I : Type*} [Fintype I]
    (P : FiniteGrp.{0} → Prop) (Q : I → FiniteGrp.{0} → Prop) (n : ℕ)
    (hcover : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E → ∃ i, Q i E) :
    gWith P n ≤ ∑ i, gWith (Q i) n := by
  classical
  let X := classesWith P n
  let Y (i : I) := classesWith (Q i) n
  have hmem (x : X) : ∃ i, x.val ∈ Y i := by
    obtain ⟨E, ⟨hcard, hP⟩, hcls⟩ := x.property
    obtain ⟨i, hi⟩ := hcover E hcard hP
    exact ⟨i, E, ⟨hcard, hi⟩, hcls⟩
  let encode (x : X) : Σ i : I, Y i := ⟨(hmem x).choose, x.val, (hmem x).choose_spec⟩
  have hencode : Function.Injective encode := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ i : I, Y i => x.2.val) h)
  let : ∀ i, Finite (Y i) := fun _ => classesWith_finite _ _
  exact (Nat.card_le_card_of_injective encode hencode).trans_eq Nat.card_sigma

private def changeQuotient {N E Q Q' : Type} [Group N] [Group E] [Group Q] [Group Q']
    (e : Q ≃* Q') (S : GroupExtension N E Q) : GroupExtension N E Q' where
  inl := S.inl
  rightHom := e.toMonoidHom.comp S.rightHom
  inl_injective := S.inl_injective
  range_inl_eq_ker_rightHom := by
    rw [S.range_inl_eq_ker_rightHom]
    ext x
    change (S.rightHom x = 1) ↔ e (S.rightHom x) = 1
    rw [← e.map_one, e.injective.eq_iff]
  rightHom_surjective := e.surjective.comp S.rightHom_surjective

private theorem gWith_solvable_quotient_extensions_le {p r q : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hr : 0 < r) (hq : Odd q) (hbound : OddElementaryExtensionBound) :
    (gWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ Group.IsSolvable Q ∧
      Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q)) (p ^ r * q) : ℝ) ≤
      (2 : ℝ) ^ oddOrderExtensionCost q p r * gWith (fun G => Group.IsSolvable G) q := by
  classical
  let X := classesWith (fun G => Group.IsSolvable G) q
  have hrep (x : X) : ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ Group.IsSolvable Q ∧ cls Q = x.val := by
    obtain ⟨Q, ⟨hcard, hsolvable⟩, hcls⟩ := x.property
    exact ⟨Q, hcard, hsolvable, hcls⟩
  let Q (x : X) := (hrep x).choose
  let P (x : X) (E : FiniteGrp.{0}) :=
    Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E (Q x))
  let : Finite X := classesWith_finite _ _
  let : Fintype X := Fintype.ofFinite X
  have hcover : gWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ Group.IsSolvable Q ∧
      Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q)) (p ^ r * q) ≤
        ∑ x : X, gWith (P x) (p ^ r * q) := by
    apply gWith_le_sum_of_cover
    rintro E _ ⟨Q₀, hcard, hsolvable, ⟨S⟩⟩
    let x : X := ⟨cls Q₀, Q₀, ⟨hcard, hsolvable⟩, rfl⟩
    have hcls : cls (Q x) = cls Q₀ := (hrep x).choose_spec.2.2
    obtain ⟨e⟩ := (cls_eq_iff _ _).mp hcls.symm
    exact ⟨x, ⟨changeQuotient e S⟩⟩
  calc
    _ ≤ ∑ x : X, (gWith (P x) (p ^ r * q) : ℝ) := by exact_mod_cast hcover
    _ ≤ ∑ _x : X, (2 : ℝ) ^ oddOrderExtensionCost q p r := by
      refine sum_le_sum fun x _ => ?_
      have hQcard : Nat.card (Q x) = q := (hrep x).choose_spec.1
      have hQsolv : Group.IsSolvable (Q x) := (hrep x).choose_spec.2.1
      have h := hbound p r (Q x) hp hp2 hr (hQcard.symm ▸ hq) hQsolv
      rw [hQcard] at h
      exact h
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card, mul_comm]
      rfl

private theorem oddSolvableExtensionRecurrence_of_cover
    (hbound : OddElementaryExtensionBound)
    (hcover : ∀ E : FiniteGrp.{0}, 1 < Nat.card E → Odd (Nat.card E) → Group.IsSolvable E →
      ∃ (p r : ℕ) (Q : FiniteGrp.{0}), p.Prime ∧ Odd p ∧ 0 < r ∧
        Nat.card E = p ^ r * Nat.card Q ∧ Group.IsSolvable Q ∧
        Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q)) :
    OddSolvableExtensionRecurrence := by
  classical
  intro n hn ho
  let Branch (i j : ℕ) (E : FiniteGrp.{0}) : Prop :=
    let p := 2 * i + 3
    let r := j + 1
    p.Prime ∧ p ^ r ∣ n ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = n / p ^ r ∧ Group.IsSolvable Q ∧
        Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q)
  have hex : gWith (fun G => Group.IsSolvable G) n ≤
      ∑ x : Fin n × Fin n, gWith (Branch x.1 x.2) n := by
    refine gWith_le_sum_of_cover _ (fun x : Fin n × Fin n => Branch x.1 x.2) n ?_
    intro E hcard hsolv
    obtain ⟨p, r, Q, hp, hoddp, hr, hproduct, hsolvQ, hext⟩ :=
      hcover E (hcard.symm ▸ hn) (hcard.symm ▸ ho) hsolv
    have hprod : p ^ r * Nat.card Q = n := hproduct.symm.trans hcard
    have hdvd : p ^ r ∣ n := ⟨_, hprod.symm⟩
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) ((dvd_pow_self p hr.ne').trans hdvd)
    have hr_lt : r < n :=
      Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd (by omega) hdvd))
    obtain ⟨k, hk⟩ := hoddp
    have hk_le : k < n := by omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    refine ⟨⟨⟨k - 1, by omega⟩, ⟨r - 1, by omega⟩⟩, ?_⟩
    dsimp only [Branch]
    rw [show 2 * (k - 1) + 3 = p by omega, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    refine ⟨hp, hdvd, Q, ?_, hsolvQ, hext⟩
    rw [← hprod, Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
  calc
    _ ≤ ∑ x : Fin n × Fin n, (gWith (Branch x.1 x.2) n : ℝ) := by exact_mod_cast hex
    _ = ∑ i ∈ range n, ∑ j ∈ range n, (gWith (Branch i j) n : ℝ) := by
      rw [Fintype.sum_prod_type]
      rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, (gWith (Branch i j) n : ℝ)) n]
      refine sum_congr rfl fun i _ => ?_
      exact Fin.sum_univ_eq_sum_range (fun j => (gWith (Branch i j) n : ℝ)) n
    _ ≤ _ := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      dsimp only
      let p := 2 * i + 3
      let r := j + 1
      by_cases hb : p.Prime ∧ p ^ r ∣ n
      · rw [ite_eq_left hb]
        let q := n / p ^ r
        have hprod : p ^ r * q = n := Nat.mul_div_cancel' hb.2
        have hq : Odd q := (Nat.odd_mul.mp (hprod.symm ▸ ho)).2
        have h := gWith_solvable_quotient_extensions_le (r := r) hb.1 (by omega) (by omega) hq hbound
        rw [hprod] at h
        simpa only [Branch, hb.1, hb.2, true_and, p, r, q] using h
      · rw [ite_eq_right hb]
        have hnone (E : FiniteGrp.{0}) : ¬ Branch i j E := fun h => hb ⟨h.1, h.2.1⟩
        simp [gWith, hnone]

/-- The fixed-quotient estimate gives the solvable odd-order recurrence. -/
theorem oddSolvableExtensionRecurrence_of_fibers (hbound : OddElementaryExtensionBound) :
    OddSolvableExtensionRecurrence := by
  refine oddSolvableExtensionRecurrence_of_cover hbound ?_
  intro E hE ho hsolv
  let : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp hE
  let : Group.IsSolvable E := hsolv
  obtain ⟨N, p, r, hN, hp, hr, ⟨e⟩⟩ := exists_normal_elementary_abelian (G := E)
  let : N.Normal := hN
  let Q := FiniteGrp.of (E ⧸ N)
  have hNcard : Nat.card N = p ^ r := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hprod : Nat.card E = p ^ r * Nat.card Q := by
    rw [← hNcard]
    exact N.card_mul_index.symm
  have hdvd : p ∣ Nat.card E :=
    (dvd_pow_self p hr.ne').trans ⟨Nat.card Q, hprod⟩
  have hpodd : Odd p := hp.odd_of_ne_two fun h => ho.not_two_dvd_nat (h ▸ hdvd)
  have hQ : Group.IsSolvable Q := inferInstanceAs (Group.IsSolvable (E ⧸ N))
  exact ⟨p, r, Q, hp, hpodd, hr, hprod, hQ,
    ⟨changeKernel e.symm (extensionOfQuotient N (MulEquiv.refl _))⟩⟩

/-- The solvability of odd-order groups and the elementary abelian extension
estimate suffice for the mixed odd-order count envelope. -/
theorem mixedOddOrderCountBound_of_extension_fibers
    (hsolvable : ∀ G : FiniteGrp.{0}, Odd (Nat.card G) → Group.IsSolvable G)
    (hbound : OddElementaryExtensionBound) : MixedOddOrderCountBound :=
  mixedOddOrderCountBound_of_recurrence hsolvable (oddSolvableExtensionRecurrence_of_fibers hbound)

end Erdos1160

/-- info: 'Erdos1160.mixedOddOrderCountBound_of_extension_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixedOddOrderCountBound_of_extension_fibers

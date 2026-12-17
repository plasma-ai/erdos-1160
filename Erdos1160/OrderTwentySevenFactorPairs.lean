module

public import Erdos1160.AbelianOrderTwentySeven
public import Erdos1160.PrimeSquareAndFifteen

/-!
# Abelian factor pairs of order product twenty-seven

The two orders are one and twenty-seven or three and nine, in either order.
Their ordered pairs of abelian isomorphism classes occur in four blocks of
sizes three, two, two, and three.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem gWith_abelian_eq_g (n : ℕ)
    (h : ∀ G : FiniteGrp.{0}, Nat.card G = n → IsAbelian G) :
    gWith IsAbelian n = g n := by
  have hs : {G : FiniteGrp.{0} | Nat.card G = n ∧ IsAbelian G} =
      {G : FiniteGrp.{0} | Nat.card G = n} := by
    ext G
    exact and_iff_left_of_imp (h G)
  rw [gWith, g, hs]

private theorem gWith_abelian_one : gWith IsAbelian 1 = 1 := by
  rw [gWith_abelian_eq_g, g_one]
  intro G hG x y
  let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG).1
  exact Subsingleton.elim _ _

private theorem gWith_abelian_three : gWith IsAbelian 3 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [gWith_abelian_eq_g, g_prime Nat.prime_three]
  intro G hG
  exact (isCyclic_of_prime_card hG).isMulCommutative.is_comm.comm

private theorem gWith_abelian_nine : gWith IsAbelian 9 = 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [gWith_abelian_eq_g, g_nine]
  intro G hG
  exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hG).is_comm.comm

private noncomputable def abelianClassEquiv {n k : ℕ} (h : gWith IsAbelian n = k) :
    classesWith IsAbelian n ≃ Fin k := by
  let : Finite (classesWith IsAbelian n) := (classesWith_finite IsAbelian n).to_subtype
  exact (Finite.equivFin _).trans (finCongr h)

private noncomputable def abelianRepresentative {n k : ℕ} (h : gWith IsAbelian n = k)
    (i : Fin k) : {G : FiniteGrp.{0} // Nat.card G = n ∧ IsAbelian G} :=
  let c := (abelianClassEquiv h).symm i
  ⟨c.property.choose, c.property.choose_spec.1⟩

private theorem exists_abelianRepresentative {n k : ℕ} (h : gWith IsAbelian n = k)
    (G : FiniteGrp.{0}) (hG : Nat.card G = n) (hab : IsAbelian G) :
    ∃ i, Nonempty (G ≃* (abelianRepresentative h i).val) := by
  let c : classesWith IsAbelian n := ⟨cls G, ⟨G, ⟨hG, hab⟩, rfl⟩⟩
  refine ⟨abelianClassEquiv h c, (cls_eq_iff _ _).mp ?_⟩
  unfold abelianRepresentative
  simp only [Equiv.symm_apply_apply]
  exact c.property.choose_spec.2.symm

private def abelianPair {n m : ℕ}
    (A : {G : FiniteGrp.{0} // Nat.card G = n ∧ IsAbelian G})
    (B : {G : FiniteGrp.{0} // Nat.card G = m ∧ IsAbelian G}) :
    {P : FiniteGrp.{0} × FiniteGrp.{0} // IsAbelian P.1 ∧ IsAbelian P.2} :=
  ⟨(A.val, B.val), ⟨A.property.2, B.property.2⟩⟩

/-- Ten ordered pairs represent the abelian groups with order product twenty-seven. -/
@[no_expose] noncomputable def orderTwentySevenAbelianFactorPair :
    Fin 10 → {P : FiniteGrp.{0} × FiniteGrp.{0} // IsAbelian P.1 ∧ IsAbelian P.2} :=
  Fin.append (m := 5) (n := 5)
    (Fin.append (m := 3) (n := 2)
      (fun j => abelianPair (abelianRepresentative gWith_abelian_one 0)
        (abelianRepresentative gWith_abelian_order_twenty_seven j))
      (fun j => abelianPair (abelianRepresentative gWith_abelian_three 0)
        (abelianRepresentative gWith_abelian_nine j)))
    (Fin.append (m := 2) (n := 3)
      (fun i => abelianPair (abelianRepresentative gWith_abelian_nine i)
        (abelianRepresentative gWith_abelian_three 0))
      (fun i => abelianPair (abelianRepresentative gWith_abelian_order_twenty_seven i)
        (abelianRepresentative gWith_abelian_one 0)))

private theorem order_product_twenty_seven_cases {a b : ℕ} (h : a * b = 27) :
    (a = 1 ∧ b = 27) ∨ (a = 3 ∧ b = 9) ∨
      (a = 9 ∧ b = 3) ∨ (a = 27 ∧ b = 1) := by
  have hd : a ∣ 3 ^ 3 := ⟨b, h.symm⟩
  obtain ⟨e, he, ha⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  interval_cases e <;> norm_num at ha <;> rw [ha] at h <;> omega

/-- Every abelian pair of order product twenty-seven is represented factor by factor. -/
theorem exists_orderTwentySevenAbelianFactorPair
    (A B : FiniteGrp.{0}) (hA : IsAbelian A) (hB : IsAbelian B)
    (hcard : Nat.card A * Nat.card B = 27) :
    ∃ i, Nonempty (A ≃* (orderTwentySevenAbelianFactorPair i).val.1) ∧
      Nonempty (B ≃* (orderTwentySevenAbelianFactorPair i).val.2) := by
  rcases order_product_twenty_seven_cases hcard with
    ⟨hAc, hBc⟩ | ⟨hAc, hBc⟩ | ⟨hAc, hBc⟩ | ⟨hAc, hBc⟩
  · obtain ⟨i, hi⟩ := exists_abelianRepresentative gWith_abelian_one A hAc hA
    obtain ⟨j, hj⟩ := exists_abelianRepresentative gWith_abelian_order_twenty_seven B hBc hB
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    refine ⟨(j.castAdd 2).castAdd 5, ?_⟩
    rw [orderTwentySevenAbelianFactorPair, Fin.append_left, Fin.append_left]
    exact ⟨hi, hj⟩
  · obtain ⟨i, hi⟩ := exists_abelianRepresentative gWith_abelian_three A hAc hA
    obtain ⟨j, hj⟩ := exists_abelianRepresentative gWith_abelian_nine B hBc hB
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    refine ⟨(j.natAdd 3).castAdd 5, ?_⟩
    rw [orderTwentySevenAbelianFactorPair, Fin.append_left, Fin.append_right]
    exact ⟨hi, hj⟩
  · obtain ⟨i, hi⟩ := exists_abelianRepresentative gWith_abelian_nine A hAc hA
    obtain ⟨j, hj⟩ := exists_abelianRepresentative gWith_abelian_three B hBc hB
    have hj0 : j = 0 := Subsingleton.elim _ _
    subst j
    refine ⟨(i.castAdd 3).natAdd 5, ?_⟩
    rw [orderTwentySevenAbelianFactorPair, Fin.append_right, Fin.append_left]
    exact ⟨hi, hj⟩
  · obtain ⟨i, hi⟩ := exists_abelianRepresentative gWith_abelian_order_twenty_seven A hAc hA
    obtain ⟨j, hj⟩ := exists_abelianRepresentative gWith_abelian_one B hBc hB
    have hj0 : j = 0 := Subsingleton.elim _ _
    subst j
    refine ⟨(i.natAdd 2).natAdd 5, ?_⟩
    rw [orderTwentySevenAbelianFactorPair, Fin.append_right, Fin.append_right]
    exact ⟨hi, hj⟩

/--
info: 'Erdos1160.exists_orderTwentySevenAbelianFactorPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_orderTwentySevenAbelianFactorPair

end Erdos1160

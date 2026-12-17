module

public import Erdos1160.AbelianProductCentralChart

/-!
# Inverting lift coordinates in central cyclic product charts
-/

@[expose] public section

open scoped commutatorElement

namespace Erdos1160

private def signedElement {G : Type*} [Group G] (s : Bool) (g : G) : G :=
  if s then g⁻¹ else g

/-- Negate a ternary coordinate when its sign is set. -/
def signedCoordinate (s : Bool) (a : Fin 3) : Fin 3 :=
  if s then -a else a

/-- Change the sign of a power coordinate when its lift is inverted and of a commutator
coordinate when exactly one of its two lifts is inverted. -/
def signedAbelianProductParameters {d : ℕ} (s : Fin d → Bool)
    (a : AbelianProductParameters d) : AbelianProductParameters d
  | .inl i => signedCoordinate (s i) (a (.inl i))
  | .inr p => signedCoordinate (xor (s p.1.1) (s p.1.2)) (a (.inr p))

private theorem signed_power {G : Type*} [Group G] {z : G} (hz : orderOf z = 3)
    (s : Bool) (a : Fin 3) :
    signedElement s (z ^ (a : ℕ)) = z ^ ((signedCoordinate s a : Fin 3) : ℕ) := by
  cases s
  · rfl
  · change (z ^ (a : ℕ))⁻¹ = z ^ ((-a : Fin 3) : ℕ)
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, ← pow_mod_orderOf, hz]
    fin_cases a <;> exact pow_zero z

private theorem signed_commutator {G : Type*} [Group G] (u v : Bool) (g h : G)
    (hc : ∀ t, Commute ⁅g, h⁆ t) :
    ⁅signedElement u g, signedElement v h⁆ = signedElement (xor u v) ⁅g, h⁆ := by
  have hl (a b : G) (hc : Commute ⁅a, b⁆ a) :
      ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ := by
    rw [commutatorElement_inv_left, ← commutatorElement_inv, mul_assoc,
      hc.inv_left.eq, inv_mul_cancel_left]
  have hr (a b : G) (hc : Commute ⁅a, b⁆ b) :
      ⁅a, b⁻¹⁆ = ⁅a, b⁆⁻¹ := by
    rw [commutatorElement_inv_right, ← commutatorElement_inv, mul_assoc,
      hc.inv_left.eq, inv_mul_cancel_left]
  cases u <;> cases v <;> simp [signedElement]
  · simpa only [commutatorElement_inv] using hr _ _ (hc _)
  · simpa only [commutatorElement_inv] using hl _ _ (hc _)
  · have hc' : Commute ⁅g⁻¹, h⁆ h := by
      rw [hl _ _ (hc _)]
      exact (hc _).inv_left
    rw [hr _ _ hc', hl _ _ (hc _), inv_inv]

private def signEquiv {C : Type*} [CommGroup C] (s : Bool) : C ≃* C where
  toFun := signedElement s
  invFun := signedElement s
  left_inv x := by cases s <;> simp [signedElement]
  right_inv x := by cases s <;> simp [signedElement]
  map_mul' x y := by cases s <;> simp [signedElement, mul_comm]

/-- Each cyclic factor can be independently inverted in a central product chart. -/
theorem HasAbelianProductChart.signed {d : ℕ} {m : Fin d → ℕ} {G : Type*} [Group G]
    {a : AbelianProductParameters d} (ha : HasAbelianProductChart G m a) (s : Fin d → Bool) :
    HasAbelianProductChart G m (signedAbelianProductParameters s a) := by
  classical
  obtain ⟨z, π, x, hz, hc, hs, hk, hx, hrel⟩ := ha
  let e : AbelianProduct m ≃* AbelianProduct m := MulEquiv.piCongrRight fun i => signEquiv (s i)
  let y (i : Fin d) := signedElement (s i) (x i)
  refine ⟨z, e.toMonoidHom.comp π, y, hz, hc, e.surjective.comp hs, ?_, ?_, ?_⟩
  · rw [MonoidHom.ker_comp_of_injective _ _ e.injective, hk]
  · intro i
    funext j
    change signedElement (s j) (π (signedElement (s i) (x i)) j) = _
    by_cases hij : j = i
    · subst j
      cases hi : s i <;> simp [signedElement, hx]
    · cases hi : s i <;> cases hj : s j <;>
        simp [signedElement, hx, abelianProductGenerator, Pi.mulSingle_eq_of_ne hij]
  · rintro (i | p)
    · have h := hrel (.inl i)
      simp only [abelianProductRelator, map_pow, FreeGroup.lift_apply_of] at h ⊢
      change signedElement (s i) (x i) ^ m i = z ^ ((signedCoordinate (s i) (a (.inl i))) : ℕ)
      rw [← signed_power hz (s i) (a (.inl i)), ← h]
      cases s i <;> simp [signedElement, inv_pow]
    · have h := hrel (.inr p)
      simp only [abelianProductRelator, map_commutatorElement, FreeGroup.lift_apply_of] at h ⊢
      change ⁅signedElement (s p.1.1) (x p.1.1), signedElement (s p.1.2) (x p.1.2)⁆ = _
      rw [signed_commutator, h]
      · exact signed_power hz _ _
      · intro t
        rw [h]
        exact (hc t).pow_left _

end Erdos1160

/-- info: 'Erdos1160.HasAbelianProductChart.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.HasAbelianProductChart.signed

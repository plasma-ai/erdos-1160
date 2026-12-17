module

public import Erdos1160.GroupExtensionCount
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/-!
# Transfer for extensions with matching nonabelian kernel actions

If the conjugation actions of two sections agree, the ratio of their
factor sets lies in the center of the kernel. The coset product transfers this
center-valued difference from a subgroup of index coprime to the kernel order.
-/

@[expose] public section

open scoped BigOperators

namespace GroupExtension.Section

variable {N E E' Q : Type*} [Group N] [Group E] [Group E'] [Group Q]
variable {S : GroupExtension N E Q} {T : GroupExtension N E' Q}

local instance transferCenterCommGroup : CommGroup (Subgroup.center N) :=
  { (inferInstance : Group (Subgroup.center N)) with mul_comm := IsMulCommutative.is_comm.comm }

private theorem factorSet_mul_lift (s : S.Section) (q r : Q) :
    S.inl (s.factorSet q r) * s (q * r) = s q * s r := by
  have h := s.coordinateEquiv_mul 1 1 q r
  change S.inl (1 * S.conjAct (s q) 1 * s.factorSet q r) * s (q * r) =
    (S.inl 1 * s q) * (S.inl 1 * s r) at h
  simpa only [map_one, one_mul] using h

private theorem factorSet_assoc (s : S.Section) (q r u : Q) :
    s.factorSet q r * s.factorSet (q * r) u =
      S.conjAct (s q) (s.factorSet r u) * s.factorSet q (r * u) := by
  apply S.inl_injective
  apply mul_right_cancel (b := s ((q * r) * u))
  have hm : S.inl (S.conjAct (s q) (s.factorSet r u)) * s q =
      s q * S.inl (s.factorSet r u) := by
    rw [S.inl_conjAct_comm, inv_mul_cancel_right]
  calc
    _ = (S.inl (s.factorSet q r) * s (q * r)) * s u := by
      rw [map_mul, mul_assoc, factorSet_mul_lift, mul_assoc]
    _ = s q * (s r * s u) := by rw [factorSet_mul_lift, mul_assoc]
    _ = s q * (S.inl (s.factorSet r u) * s (r * u)) := by rw [factorSet_mul_lift]
    _ = S.inl (S.conjAct (s q) (s.factorSet r u)) * (s q * s (r * u)) := by
      rw [← mul_assoc (S.inl (S.conjAct (s q) (s.factorSet r u))), hm, mul_assoc]
    _ = _ := by
      rw [map_mul S.inl, mul_assoc q r u, mul_assoc, factorSet_mul_lift s q (r * u)]

private theorem conjAct_inl_eq_conj (n : N) :
    S.conjAct (S.inl n) = MulAut.conj n := by
  ext m
  apply S.inl_injective
  rw [S.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]

private theorem factorSet_div_mem_center (s : S.Section) (t : T.Section)
    (hAction : ∀ q : Q, S.conjAct (s q) = T.conjAct (t q)) (q r : Q) :
    s.factorSet q r / t.factorSet q r ∈ Subgroup.center N := by
  have ha : MulAut.conj (s.factorSet q r) = MulAut.conj (t.factorSet q r) := by
    apply mul_right_cancel (b := S.conjAct (s (q * r)))
    calc
      _ = S.conjAct (s q * s r) := by
        rw [← conjAct_inl_eq_conj (S := S), ← map_mul, factorSet_mul_lift]
      _ = T.conjAct (t q * t r) := by simp only [map_mul, hAction]
      _ = _ := by
        rw [← factorSet_mul_lift t, map_mul, conjAct_inl_eq_conj, hAction]
  have hc : MulAut.conj (s.factorSet q r / t.factorSet q r) = 1 := by
    rw [map_div, ha, div_self']
  rw [Subgroup.mem_center_iff]
  intro n
  have hn := DFunLike.congr_fun hc n
  change (s.factorSet q r / t.factorSet q r) * n *
    (s.factorSet q r / t.factorSet q r)⁻¹ = n at hn
  exact (mul_inv_eq_iff_eq_mul.mp hn).symm

private theorem mul_div_mul_of_center_right {a a' b b' : N}
    (hb : b / b' ∈ Subgroup.center N) :
    (a * b) / (a' * b') = (a / a') * (b / b') := by
  calc
    _ = a * (b / b') * a'⁻¹ := by simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
    _ = a * a'⁻¹ * (b / b') := by
      rw [mul_assoc, ← Subgroup.mem_center_iff.mp hb a'⁻¹, ← mul_assoc]
    _ = _ := by rw [div_eq_mul_inv a a']

private noncomputable def factorDifference (s : S.Section) (t : T.Section)
    (hAction : ∀ q : Q, S.conjAct (s q) = T.conjAct (t q)) (q r : Q) :
    Subgroup.center N :=
  ⟨s.factorSet q r / t.factorSet q r, factorSet_div_mem_center s t hAction q r⟩

private theorem factorDifference_cocycle (s : S.Section) (t : T.Section)
    (hAction : ∀ q : Q, S.conjAct (s q) = T.conjAct (t q)) (q r u : Q) :
    factorDifference s t hAction q r * factorDifference s t hAction (q * r) u =
      Subgroup.centerCongr (S.conjAct (s q)) (factorDifference s t hAction r u) *
        factorDifference s t hAction q (r * u) := by
  apply Subtype.ext
  change (s.factorSet q r / t.factorSet q r) * (s.factorSet (q * r) u / t.factorSet (q * r) u) =
    S.conjAct (s q) (s.factorSet r u / t.factorSet r u) *
      (s.factorSet q (r * u) / t.factorSet q (r * u))
  rw [← mul_div_mul_of_center_right (factorSet_div_mem_center s t hAction (q * r) u),
    factorSet_assoc s, factorSet_assoc t, ← hAction q,
    mul_div_mul_of_center_right (factorSet_div_mem_center s t hAction q (r * u)), map_div]

private noncomputable def transferRemainder (P : Subgroup Q) (q : Q) (x : Q ⧸ P) : Q :=
  (q • x).out⁻¹ * q * x.out

private theorem transferRemainder_mem (P : Subgroup Q) (q : Q) (x : Q ⧸ P) :
    transferRemainder P q x ∈ P := by
  unfold transferRemainder
  rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul]
  exact (MulAction.Quotient.coe_smul_out P q x).symm

private theorem transferRemainder_mul (P : Subgroup Q) (q r : Q) (x : Q ⧸ P) :
    transferRemainder P q (r • x) * transferRemainder P r x =
      transferRemainder P (q * r) x := by
  simp only [transferRemainder, mul_smul]
  group

private theorem transferRemainder_out_mul (P : Subgroup Q) (q : Q) (x : Q ⧸ P) :
    (q • x).out * transferRemainder P q x = q * x.out := by
  unfold transferRemainder
  group

private noncomputable def cosetDifference (D : Q → Q → Subgroup.center N)
    (P : Subgroup Q) (q : Q) (x : Q ⧸ P) : Subgroup.center N :=
  D q x.out / D (q • x).out (transferRemainder P q x)

private theorem cosetDifference_mul (D : Q → Q → Subgroup.center N)
    (A : Q → MulAut (Subgroup.center N)) (P : Subgroup Q)
    (hD : ∀ q r u, D q r * D (q * r) u = A q (D r u) * D q (r * u))
    (hLocal : ∀ q r : Q, q ∈ P → r ∈ P → D q r = 1) (q r : Q) (x : Q ⧸ P) :
    cosetDifference D P q (r • x) * A q (cosetDifference D P r x) =
      D q r * cosetDifference D P (q * r) x := by
  let y := r • x
  let z := q • y
  let j := transferRemainder P q y
  let k := transferRemainder P r x
  have hy : y.out * k = r * x.out := transferRemainder_out_mul P r x
  have hz : z.out * j = q * y.out := transferRemainder_out_mul P q y
  have hjk : j * k = transferRemainder P (q * r) x := transferRemainder_mul P q r x
  have hD₁ := hD q r x.out
  have hD₂ := hD q y.out k
  rw [hy] at hD₂
  have hD₃ := hD z.out j k
  rw [hLocal j k (transferRemainder_mem P q y) (transferRemainder_mem P r x),
    map_one, one_mul, hz] at hD₃
  change D q y.out / D z.out j * A q (D r x.out / D y.out k) = _
  rw [map_div, div_mul_div_comm]
  calc
    _ = (D q y.out * D (q * y.out) k * A q (D r x.out)) /
        (D z.out (j * k) * A q (D y.out k)) := by
      rw [← hD₃, div_eq_div_iff_mul_eq_mul]
      ac_rfl
    _ = (A q (D y.out k) * (D q (r * x.out) * A q (D r x.out))) /
        (A q (D y.out k) * D z.out (j * k)) := by
      rw [hD₂]
      ac_rfl
    _ = D q r * cosetDifference D P (q * r) x := by
      rw [mul_div_mul_left_eq_div, mul_comm (D q (r * x.out)), ← hD₁, hjk]
      simp only [cosetDifference, mul_smul, z, y]
      rw [mul_div_assoc]

/-- Equal conjugation actions and equal local factor sets determine the
extension when the subgroup has index coprime to the kernel order. -/
theorem equiv_of_same_data_on_subgroup [Finite N] [Finite Q]
    (s : S.Section) (t : T.Section) (hs : s 1 = 1) (ht : t 1 = 1)
    (hAction : ∀ q : Q, S.conjAct (s q) = T.conjAct (t q))
    (P : Subgroup Q) (hIndex : (Nat.card N).Coprime P.index)
    (hFactors : ∀ q r : Q, q ∈ P → r ∈ P → s.factorSet q r = t.factorSet q r) :
    Nonempty (S.Equiv T) := by
  classical
  let := Fintype.ofFinite (Q ⧸ P)
  let Z := Subgroup.center N
  let D := factorDifference s t hAction
  let A (q : Q) : MulAut Z := Subgroup.centerCongr (S.conjAct (s q))
  let δ := cosetDifference D P
  have hLocal (q r : Q) (hq : q ∈ P) (hr : r ∈ P) : D q r = 1 := by
    apply Subtype.ext
    change s.factorSet q r / t.factorSet q r = 1
    rw [hFactors q r hq hr, div_self']
  let B (q : Q) : Z := ∏ x : Q ⧸ P, δ q x
  have hB (q r : Q) : B q * A q (B r) = D q r ^ P.index * B (q * r) := by
    have hperm : (∏ x : Q ⧸ P, δ q (r • x)) = B q :=
      Fintype.prod_equiv (MulAction.toPerm r) _ _ fun _ => rfl
    calc
      _ = ∏ x : Q ⧸ P, δ q (r • x) * A q (δ r x) := by
        rw [Finset.prod_mul_distrib, ← map_prod, hperm]
      _ = _ := by
        simp_rw [δ, cosetDifference_mul D A P (factorDifference_cocycle s t hAction) hLocal]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          ← P.index_eq_card]
  have hIndexZ : (Nat.card Z).Coprime P.index :=
    hIndex.coprime_dvd_left Z.card_subgroup_dvd_card
  let c (q : Q) := (powCoprime hIndexZ).symm (B q)
  have hc (q : Q) : c q ^ P.index = B q := (powCoprime hIndexZ).apply_symm_apply (B q)
  have hCorrection (q r : Q) :
      c q * A q (c r) = D q r * c (q * r) := by
    apply hIndexZ.pow_left_bijective.injective
    simp only [mul_pow, ← map_pow, hc]
    exact hB q r
  have hcOne : c 1 = 1 := by
    have hA : A 1 = 1 := by
      ext a
      change S.conjAct (s 1) (a : N) = a
      rw [hs, map_one, MulAut.one_apply]
    have h := hCorrection 1 1
    rw [hA, MulAut.one_apply, hLocal 1 1 P.one_mem P.one_mem, one_mul, mul_one] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  let f : N × Q ≃ N × Q :=
    { toFun := fun x => (x.1 * (c x.2 : N), x.2)
      invFun := fun x => (x.1 / (c x.2 : N), x.2)
      left_inv := fun x => Prod.ext (mul_div_cancel_right _ _) rfl
      right_inv := fun x => Prod.ext (div_mul_cancel _ _) rfl }
  let e : E ≃ E' := s.coordinateEquiv.symm.trans (f.trans t.coordinateEquiv)
  refine ⟨{ e with map_mul' := ?_, inl_comm := ?_, rightHom_comm := ?_ }⟩
  · intro a b
    obtain ⟨⟨n, q⟩, rfl⟩ := s.coordinateEquiv.surjective a
    obtain ⟨⟨m, r⟩, rfl⟩ := s.coordinateEquiv.surjective b
    change t.coordinateEquiv (f (s.coordinateEquiv.symm
      (s.coordinateEquiv (n, q) * s.coordinateEquiv (m, r)))) =
      t.coordinateEquiv (f (s.coordinateEquiv.symm (s.coordinateEquiv (n, q)))) *
      t.coordinateEquiv (f (s.coordinateEquiv.symm (s.coordinateEquiv (m, r))))
    rw [← s.coordinateEquiv_mul]
    simp only [Equiv.symm_apply_apply]
    change t.coordinateEquiv ((n * S.conjAct (s q) m * s.factorSet q r) * (c (q * r) : N), q * r) =
      t.coordinateEquiv (n * (c q : N), q) * t.coordinateEquiv (m * (c r : N), r)
    rw [← t.coordinateEquiv_mul]
    congr 1
    refine Prod.ext ?_ rfl
    simp only [map_mul, ← hAction]
    have h := congrArg Subtype.val (hCorrection q r)
    change (c q : N) * S.conjAct (s q) (c r : N) =
      (s.factorSet q r / t.factorSet q r) * (c (q * r) : N) at h
    calc
      _ = (n * S.conjAct (s q) m) *
          ((s.factorSet q r / t.factorSet q r) * t.factorSet q r) * (c (q * r) : N) := by
        rw [div_mul_cancel]
      _ = (n * S.conjAct (s q) m) *
          ((s.factorSet q r / t.factorSet q r) * (c (q * r) : N)) * t.factorSet q r := by
        rw [mul_assoc _ _ (c (q * r) : N), mul_assoc (s.factorSet q r / t.factorSet q r),
          Subgroup.mem_center_iff.mp (c (q * r)).property (t.factorSet q r),
          ← mul_assoc, ← mul_assoc]
        group
      _ = _ := by
        rw [← h]
        rw [mul_assoc n (c q : N),
          ← mul_assoc (c q : N) (S.conjAct (s q) m),
          ← Subgroup.mem_center_iff.mp (c q).property (S.conjAct (s q) m)]
        group
  · funext n
    have he : s.coordinateEquiv (n, 1) = S.inl n := by
      change S.inl n * s 1 = S.inl n
      rw [hs, mul_one]
    change t.coordinateEquiv (f (s.coordinateEquiv.symm (S.inl n))) = T.inl n
    rw [← he, Equiv.symm_apply_apply]
    change T.inl (n * (c 1 : N)) * t 1 = T.inl n
    rw [hcOne, ht, Subgroup.coe_one, mul_one, mul_one]
  · funext a
    obtain ⟨⟨n, q⟩, rfl⟩ := s.coordinateEquiv.surjective a
    change T.rightHom (t.coordinateEquiv (f (s.coordinateEquiv.symm
      (s.coordinateEquiv (n, q))))) = S.rightHom (s.coordinateEquiv (n, q))
    rw [Equiv.symm_apply_apply]
    change T.rightHom (T.inl (n * (c q : N)) * t q) = S.rightHom (S.inl n * s q)
    simp

end GroupExtension.Section

/-- info: 'GroupExtension.Section.equiv_of_same_data_on_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.Section.equiv_of_same_data_on_subgroup

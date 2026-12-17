module

public import Erdos1160.GroupExtensionCount
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Transfer for extensions with an abelian kernel

Two extensions with the same action on an abelian kernel are equivalent if their
factor sets agree on a subgroup of index coprime to the order of the kernel.
-/

@[expose] public section

namespace GroupExtension.Section

open scoped BigOperators

variable {N E E' Q : Type*} [CommGroup N] [Group E] [Group E'] [Group Q]
variable {S : GroupExtension N E Q} {T : GroupExtension N E' Q}

private noncomputable def remainder (P : Subgroup Q) (q : Q) (x : Q ⧸ P) : Q :=
  (q • x).out⁻¹ * q * x.out

private theorem remainder_mem (P : Subgroup Q) (q : Q) (x : Q ⧸ P) :
    remainder P q x ∈ P := by
  unfold remainder
  rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul]
  exact (MulAction.Quotient.coe_smul_out P q x).symm

private theorem remainder_mul (P : Subgroup Q) (q r : Q) (x : Q ⧸ P) :
    remainder P q (r • x) * remainder P r x = remainder P (q * r) x := by
  simp only [remainder, mul_smul]
  group

private noncomputable def discrepancy (s : S.Section) (P : Subgroup Q) (q : Q)
    (x : Q ⧸ P) : N :=
  Function.invFun S.inl (s q * s x.out * (s (q • x).out * s (remainder P q x))⁻¹)

private theorem lift_discrepancy (s : S.Section) (P : Subgroup Q) (q : Q)
    (x : Q ⧸ P) :
    S.inl (discrepancy s P q x) * (s (q • x).out * s (remainder P q x)) =
      s q * s x.out := by
  unfold discrepancy
  rw [Function.invFun_eq (f := S.inl), inv_mul_cancel_right]
  rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  simp only [map_mul, map_inv, rightHom_section, remainder]
  group

private theorem lift_factorSet (s : S.Section) (q r : Q) :
    S.inl (s.factorSet q r) * s (q * r) = s q * s r := by
  unfold factorSet
  rw [Function.invFun_eq (f := S.inl), inv_mul_cancel_right]
  rw [← MonoidHom.mem_range]
  exact s.mul_mul_mul_inv_mem_range_inl q r

private theorem lift_conjAct (e : E) (n : N) :
    S.inl (S.conjAct e n) * e = e * S.inl n := by
  rw [S.inl_conjAct_comm, inv_mul_cancel_right]

private theorem discrepancy_mul (s : S.Section) (P : Subgroup Q) (q r : Q) (x : Q ⧸ P) :
    S.conjAct (s q) (discrepancy s P r x) * discrepancy s P q (r • x) *
      S.conjAct (s (q • (r • x)).out) (s.factorSet
        (remainder P q (r • x)) (remainder P r x)) =
      s.factorSet q r * discrepancy s P (q * r) x := by
  apply S.inl_injective
  apply mul_right_cancel (b := s ((q * r) • x).out * s (remainder P (q * r) x))
  rw [← remainder_mul P q r x, mul_smul, map_mul, map_mul]
  let a := s (q • (r • x)).out
  let b := s (remainder P q (r • x))
  let d := s (remainder P r x)
  let u := S.inl (S.conjAct (s q) (discrepancy s P r x))
  let v := S.inl (discrepancy s P q (r • x))
  let k := s.factorSet (remainder P q (r • x)) (remainder P r x)
  let w := s (remainder P q (r • x) * remainder P r x)
  change u * v * S.inl (S.conjAct a k) * (a * w) = _
  calc
    _ = u * ((v * (a * b)) * d) := by
      have hk : S.inl k * w = b * d := lift_factorSet s _ _
      calc
        _ = u * (v * ((S.inl (S.conjAct a k) * a) * w)) := by group
        _ = u * (v * (a * (b * d))) := by rw [lift_conjAct, mul_assoc a, hk]
        _ = _ := by group
    _ = u * (s q * (s (r • x).out * d)) := by
      have hv : v * (a * b) = s q * s (r • x).out := lift_discrepancy s P q (r • x)
      rw [hv, mul_assoc (s q)]
    _ = s q * (s r * s x.out) := by
      rw [← mul_assoc u, lift_conjAct, mul_assoc]
      exact congrArg (s q * ·) (lift_discrepancy s P r x)
    _ = _ := by
      rw [map_mul, mul_assoc _ (S.inl (discrepancy s P (q * r) x)), ← mul_smul,
        remainder_mul P q r x, lift_discrepancy]
      rw [← mul_assoc (s q), ← lift_factorSet s q r, mul_assoc]

private theorem discrepancy_div_mul (s : S.Section) (t : T.Section)
    (hAction : ∀ q : Q, S.conjAct (s q) = T.conjAct (t q))
    (P : Subgroup Q)
    (hFactors : ∀ q r : Q, q ∈ P → r ∈ P → s.factorSet q r = t.factorSet q r)
    (q r : Q) (x : Q ⧸ P) :
    (discrepancy s P q (r • x) / discrepancy t P q (r • x)) *
      S.conjAct (s q) (discrepancy s P r x / discrepancy t P r x) =
      (s.factorSet q r / t.factorSet q r) *
        (discrepancy s P (q * r) x / discrepancy t P (q * r) x) := by
  have h := discrepancy_mul s P q r x
  have h' := discrepancy_mul t P q r x
  rw [← hAction, ← hAction, ← hFactors _ _ (remainder_mem P q (r • x))
    (remainder_mem P r x)] at h'
  have hh := congrArg₂ (· / ·) h h'
  rw [mul_div_mul_right_eq_div, mul_div_mul_comm, mul_div_mul_comm] at hh
  rw [map_div, mul_comm]
  exact hh

/-- Same conjugation actions and local factor sets yield a global equivalence. -/
theorem equiv_of_same_abelian_data_on_subgroup [Finite Q]
    (s : S.Section) (t : T.Section) (hs : s 1 = 1) (ht : t 1 = 1)
    (hAction : ∀ q : Q, S.conjAct (s q) = T.conjAct (t q))
    (P : Subgroup Q) (hIndex : (Nat.card N).Coprime P.index)
    (hFactors : ∀ q r : Q, q ∈ P → r ∈ P → s.factorSet q r = t.factorSet q r) :
    Nonempty (S.Equiv T) := by
  classical
  let := Fintype.ofFinite (Q ⧸ P)
  let δ (q : Q) (x : Q ⧸ P) := discrepancy s P q x / discrepancy t P q x
  let B (q : Q) := ∏ x : Q ⧸ P, δ q x
  have hB (q r : Q) :
      B q * S.conjAct (s q) (B r) =
        (s.factorSet q r / t.factorSet q r) ^ P.index * B (q * r) := by
    have hperm : (∏ x : Q ⧸ P, δ q (r • x)) = B q :=
      Fintype.prod_equiv (MulAction.toPerm r) _ _ fun _ => rfl
    calc
      _ = ∏ x : Q ⧸ P, δ q (r • x) * S.conjAct (s q) (δ r x) := by
        rw [Finset.prod_mul_distrib, ← map_prod, hperm]
      _ = _ := by
        simp_rw [δ, discrepancy_div_mul s t hAction P hFactors]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          ← P.index_eq_card]
  let c (q : Q) := (powCoprime hIndex).symm (B q)
  have hc (q : Q) : c q ^ P.index = B q := (powCoprime hIndex).apply_symm_apply (B q)
  have hCorrection (q r : Q) :
      c q * S.conjAct (s q) (c r) = (s.factorSet q r / t.factorSet q r) * c (q * r) := by
    apply hIndex.pow_left_bijective.injective
    simp only [mul_pow, ← map_pow, hc]
    exact hB q r
  have hcOne : c 1 = 1 := by
    have h := hCorrection 1 1
    rw [hs, map_one, MulAut.one_apply, s.factorSet_one_left hs, t.factorSet_one_left ht,
      div_one, one_mul, one_mul] at h
    exact mul_right_cancel (h.trans (one_mul _).symm)
  let f : N × Q ≃ N × Q :=
    { toFun := fun x => (x.1 * c x.2, x.2)
      invFun := fun x => (x.1 / c x.2, x.2)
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
    change t.coordinateEquiv ((n * S.conjAct (s q) m * s.factorSet q r) * c (q * r), q * r) =
      t.coordinateEquiv (n * c q, q) * t.coordinateEquiv (m * c r, r)
    rw [← t.coordinateEquiv_mul]
    congr 1
    refine Prod.ext ?_ rfl
    simp only [map_mul, ← hAction]
    calc
      _ = (n * S.conjAct (s q) m) *
          ((s.factorSet q r / t.factorSet q r) * t.factorSet q r) * c (q * r) := by
        rw [div_mul_cancel]
      _ = (n * S.conjAct (s q) m) *
          ((s.factorSet q r / t.factorSet q r) * c (q * r)) * t.factorSet q r := by ac_rfl
      _ = _ := by rw [← hCorrection]; ac_rfl
  · funext n
    have he : s.coordinateEquiv (n, 1) = S.inl n := by
      change S.inl n * s 1 = S.inl n
      rw [hs, mul_one]
    change t.coordinateEquiv (f (s.coordinateEquiv.symm (S.inl n))) = T.inl n
    rw [← he, Equiv.symm_apply_apply]
    change T.inl (n * c 1) * t 1 = T.inl n
    rw [hcOne, ht, mul_one, mul_one]
  · funext a
    obtain ⟨⟨n, q⟩, rfl⟩ := s.coordinateEquiv.surjective a
    change T.rightHom (t.coordinateEquiv (f (s.coordinateEquiv.symm
      (s.coordinateEquiv (n, q))))) = S.rightHom (s.coordinateEquiv (n, q))
    rw [Equiv.symm_apply_apply]
    change T.rightHom (T.inl (n * c q) * t q) = S.rightHom (S.inl n * s q)
    simp

end GroupExtension.Section

namespace GroupExtension

variable {N E E' Q : Type*} [Group N] [Group E] [Group E'] [Group Q]

/-- Restrict a group extension to the preimage of a quotient subgroup. -/
def restrict (S : GroupExtension N E Q) (P : Subgroup Q) :
    GroupExtension N (P.comap S.rightHom) P where
  inl := S.inl.codRestrict (P.comap S.rightHom) fun n => by
    change S.rightHom (S.inl n) ∈ P
    rw [S.rightHom_inl]
    exact P.one_mem
  rightHom := (S.rightHom.comp (P.comap S.rightHom).subtype).codRestrict P
    fun x => x.property
  inl_injective := fun _ _ h => S.inl_injective (congrArg Subtype.val h)
  range_inl_eq_ker_rightHom := by
    ext x
    change (∃ n : N, (⟨S.inl n, _⟩ : P.comap S.rightHom) = x) ↔
      (⟨S.rightHom x, _⟩ : P) = 1
    rw [Subtype.ext_iff]
    change (∃ n : N, (⟨S.inl n, _⟩ : P.comap S.rightHom) = x) ↔ S.rightHom x = 1
    simp only [Subtype.ext_iff]
    rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  rightHom_surjective := by
    intro q
    obtain ⟨x, hx⟩ := S.rightHom_surjective q
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change S.rightHom x ∈ P
    rw [hx]
    exact q.property

@[simp]
theorem restrict_inl_coe (S : GroupExtension N E Q) (P : Subgroup Q) (n : N) :
    ((S.restrict P).inl n : E) = S.inl n := rfl

@[simp]
theorem restrict_rightHom_coe (S : GroupExtension N E Q) (P : Subgroup Q)
    (e : P.comap S.rightHom) : ((S.restrict P).rightHom e : Q) = S.rightHom e := rfl

end GroupExtension

namespace GroupExtension

variable {N E E' Q : Type*} [CommGroup N] [Group E] [Group E'] [Group Q]

private theorem conjAct_eq_of_rightHom_eq (S : GroupExtension N E Q) {a b : E}
    (h : S.rightHom a = S.rightHom b) : S.conjAct a = S.conjAct b := by
  have hk : a * b⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨n, hn⟩ := hk
  have hab : a = S.inl n * b := by rw [hn, inv_mul_cancel_right]
  have hact : S.conjAct (S.inl n) = 1 := by
    ext m
    apply S.inl_injective
    have hcomm : S.inl n * S.inl m = S.inl m * S.inl n :=
      (S.inl.map_mul n m).symm.trans <| (congrArg S.inl (mul_comm n m)).trans (S.inl.map_mul m n)
    rw [S.inl_conjAct_comm, MulAut.one_apply, hcomm, mul_assoc, mul_inv_cancel, mul_one]
  rw [hab, map_mul, hact, one_mul]

/-- The conjugation action of the quotient on the abelian kernel. -/
noncomputable def quotientAction (S : GroupExtension N E Q) : Q →* MulAut N where
  toFun q := S.conjAct (S.normalizedSection q)
  map_one' := by simp
  map_mul' q r := by
    rw [← map_mul]
    apply conjAct_eq_of_rightHom_eq
    simp

theorem quotientAction_apply (S : GroupExtension N E Q) (e : E) :
    S.quotientAction (S.rightHom e) = S.conjAct e :=
  S.conjAct_eq_of_rightHom_eq (S.normalizedSection.rightHom_section _)

/-- Restriction to a subgroup of coprime index determines an abelian extension with fixed action. -/
theorem equiv_of_equiv_restrict [Finite Q] {S : GroupExtension N E Q} {T : GroupExtension N E' Q}
    (hAction : S.quotientAction = T.quotientAction) (P : Subgroup Q)
    (hIndex : (Nat.card N).Coprime P.index)
    (e : (S.restrict P).Equiv (T.restrict P)) : Nonempty (S.Equiv T) := by
  classical
  let s := S.normalizedSection
  let sOn (q : P) : P.comap S.rightHom := ⟨s q, by
    change S.rightHom (s q) ∈ P
    rw [s.rightHom_section]
    exact q.property⟩
  let t : T.Section :=
    { toFun := fun q => if hq : q ∈ P then (e (sOn ⟨q, hq⟩) : E') else T.normalizedSection q
      rightInverse_rightHom := fun q => by
        change T.rightHom
          (if hq : q ∈ P then (e (sOn ⟨q, hq⟩) : E') else T.normalizedSection q) = q
        by_cases hq : q ∈ P
        · rw [dite_eq_left hq]
          rw [← restrict_rightHom_coe T P, e.rightHom_map, restrict_rightHom_coe S P]
          exact s.rightHom_section q
        · rw [dite_eq_right hq, T.normalizedSection.rightHom_section] }
  have htOn (q : P) : t q = (e (sOn q) : E') := by
    change (if hq : (q : Q) ∈ P then (e (sOn ⟨q, hq⟩) : E') else T.normalizedSection q) = _
    rw [dite_eq_left q.property]
  have hs : s 1 = 1 := S.normalizedSection_one
  have ht : t 1 = 1 := by
    have h : sOn (1 : P) = 1 := Subtype.ext hs
    simpa [h] using htOn (1 : P)
  refine Section.equiv_of_same_abelian_data_on_subgroup s t hs ht ?_ P hIndex ?_
  · intro q
    rw [← S.quotientAction_apply, ← T.quotientAction_apply,
      s.rightHom_section, t.rightHom_section, hAction]
  · intro q r hq hr
    apply T.inl_injective
    apply mul_right_cancel (b := t (q * r))
    rw [Section.lift_factorSet t]
    have h :
        (S.restrict P).inl (s.factorSet q r) * sOn (⟨q, hq⟩ * ⟨r, hr⟩) =
          sOn ⟨q, hq⟩ * sOn ⟨r, hr⟩ :=
      Subtype.ext (Section.lift_factorSet s q r)
    have he := congrArg (fun x => (e x : E')) h
    simp only [map_mul, Subgroup.coe_mul, e.map_inl, restrict_inl_coe, ← htOn] at he
    exact he

end GroupExtension

/--
info: 'GroupExtension.Section.equiv_of_same_abelian_data_on_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.Section.equiv_of_same_abelian_data_on_subgroup

/--
info: 'GroupExtension.equiv_of_equiv_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.equiv_of_equiv_restrict

module

public import Erdos1160.MarkedOrbitMoverCount
public import Erdos1160.MarkedStabilizerFixedPoint
public import Erdos1160.Order11520MarkedStabilizer
import Mathlib.Logic.Equiv.Option

@[expose] public section

open MulAction Subgroup Equiv

namespace Erdos1160.SeedFourteen

/-- The families indexed by the four possible maximal subgroup orders. -/
def HasOrder11520Mark (h : ℕ) (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ ∃ H : Subgroup G, Nat.card H = h ∧
    (∃ P : Sylow 5 G, normalizer (P : Set G) ≤ H) ∧
    ∃ t : G, orderOf t = 2 ∧ H ⊔ zpowers t = ⊤

theorem faith_coset_of_simple {G : Type} [Group G] [IsSimpleGroup G] (H : Subgroup G) (hh : H ≠ ⊤) :
    Function.Injective (toPermHom G (G ⧸ H)) :=
  (MonoidHom.ker_eq_bot_iff _).mp (H.normalCore_eq_ker.symm.trans
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
      (fun he => hh (top_le_iff.mp (he ▸ H.normalCore_le)))))

private def oneSumOption (B : Type) : Fin 1 ⊕ B ≃ Option B where
  toFun := Sum.elim (fun _ => none) some
  invFun := Option.elim' (Sum.inl 0) Sum.inr
  left_inv := by rintro (i | x); exact congrArg Sum.inl (Subsingleton.elim _ i); rfl
  right_inv := by rintro (_ | x) <;> rfl

theorem orbit_model_on_sylow_two_cosets {G A : FiniteGrp.{0}} [IsSimpleGroup G] {H : Subgroup G}
    (hg : Nat.card G = 11520) (m : A ≃* H) {ι : Type} (K : ι → Subgroup A)
    (labels : Finset (List ι)) (t : G) (ht : orderOf t = 2) (hgen : H ⊔ zpowers t = ⊤)
    (hmodel : ∀ (X : Type) [Finite X] [MulAction A X], Nat.card X = 45 →
      (∀ x : X, IsPGroup 2 (stabilizer A x)) →
      ∃ l ∈ labels, ∃ e : OrbitProfileSpace K l ≃ X,
        ∀ (a : A) (i : Fin l.length) (q : A ⧸ K (l.get i)), e ⟨i,a • q⟩ = a • e ⟨i,q⟩) :
    ∃ l ∈ labels, ∃ v : OrbitMoverPartner (OrbitMoverSpace K l 0) 45,
      Nonempty (G ≃* ↥((orbitMoverAction K l 0).range ⊔ zpowers v.val)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R : Sylow 2 G := default
  let X := G ⧸ R.toSubgroup
  let f := toPermHom G X
  let j := H.subtype.comp m.toMonoidHom
  let : MulAction A X := MulAction.compHom X j
  have hi := (sylow_card_index_of_card_eq_prime_pow_mul R (a := 8) (k := 45) hg (by decide)).2
  have hx : Nat.card X = 45 := R.toSubgroup.index_eq_card.symm.trans hi
  have hbin (x : X) : IsPGroup 2 (stabilizer A x) := by
    let o : X := (1 : G)
    obtain ⟨g,hg'⟩ := exists_smul_eq G o x
    have hs : stabilizer G x = R.toSubgroup.map (MulAut.conj g).toMonoidHom := by
      rw [← hg',stabilizer_smul_eq_stabilizer_map_conj,show stabilizer G o = R.toSubgroup from stabilizer_quotient _]
    let g' := (j.comp (stabilizer A x).subtype).codRestrict (stabilizer G x) (fun z => z.property)
    have hj : Function.Injective j := H.subtype_injective.comp m.injective
    have hinj : Function.Injective g' := fun _ _ he => Subtype.ext (hj (congrArg (fun v : stabilizer G x => v.val) he))
    exact (hs.symm ▸ (R.isPGroup'.map (MulAut.conj g).toMonoidHom)).of_injective g' hinj
  obtain ⟨l,hl,e,he⟩ := hmodel X hx hbin
  let e' := (Equiv.emptySum (Fin 0) _).trans e
  have hh : R.toSubgroup ≠ ⊤ := by intro h; rw [h,index_top] at hi; contradiction
  refine ⟨l,hl,exists_orbitMoverPartner m f (faith_coset_of_simple _ hh) t ht hgen K l 0 45 hx e' ?_⟩
  rintro a (i | ⟨i,q⟩)
  · exact Fin.elim0 i
  · exact he a i q

theorem orbit_model_on_marked_cosets {G A : FiniteGrp.{0}} [IsSimpleGroup G] {H : Subgroup G}
    (hg : Nat.card G = 11520) (m : A ≃* H) {ι : Type} (K : ι → Subgroup A) (labels : Finset (List ι))
    (P : Sylow 5 G) (hN : normalizer (P : Set G) ≤ H) (t : G) (ht : orderOf t = 2)
    (hgen : H ⊔ zpowers t = ⊤) {d : ℕ} (hd : H.index = d+1) (hd0 : 0 < d)
    (hmodel : ∀ (X : Type) [Finite X] [MulAction A X], Nat.card X = d →
      (∀ x : X, ¬ 5 ∣ Nat.card (stabilizer A x)) →
      ∃ l ∈ labels, ∃ e : OrbitProfileSpace K l ≃ X,
        ∀ (a : A) (i : Fin l.length) (q : A ⧸ K (l.get i)), e ⟨i,a • q⟩ = a • e ⟨i,q⟩) :
    ∃ l ∈ labels, ∃ v : OrbitMoverPartner (OrbitMoverSpace K l 1) (d+1),
      Nonempty (G ≃* ↥((orbitMoverAction K l 1).range ⊔ zpowers v.val)) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let X := G ⧸ H
  let o : X := (1 : G)
  let j := H.subtype.comp m.toMonoidHom
  let f := toPermHom G X
  let : MulAction A X := MulAction.compHom X j
  have ho (a : A) : a • o = o :=
    (show j a ∈ stabilizer G o from (stabilizer_quotient H).symm ▸ (m a).property)
  let Y := {x : X // x ≠ o}
  let : MulAction A Y := {
    smul a x := ⟨a • x.val, fun h => x.property ((MulAction.injective a) (h.trans (ho a).symm))⟩
    one_smul x := Subtype.ext (one_smul A x.val)
    mul_smul a b x := Subtype.ext (mul_smul a b x.val) }
  have hx : Nat.card X = d+1 := H.index_eq_card.symm.trans hd
  have hy : Nat.card Y = d := by
    have h := Set.ncard_compl ({o} : Set X)
    rw [Set.ncard_singleton,hx] at h
    exact h
  have hfree (x : Y) (h5 : 5 ∣ Nat.card (stabilizer A x)) : False := by
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := stabilizer A x) 5 h5
    have hj : Function.Injective j := H.subtype_injective.comp m.injective
    have hz' : orderOf (j z.val) = 5 := (orderOf_injective j hj z.val).trans ((Subgroup.orderOf_coe z).trans hz)
    have hfix : j z.val • x.val = x.val := congrArg Subtype.val (show z.val • x = x from z.property)
    exact x.property (eq_base_of_prime_order_in_marked_stabilizer P (fun Q =>
      (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 2304) hg (by decide)).1) H hN _ _ hz' (m z.val).property hfix)
  obtain ⟨l,hl,e,he⟩ := hmodel Y hy hfree
  let e' := (oneSumOption _).trans (((Equiv.optionSubtype o).symm e).val)
  have hh : H ≠ ⊤ := by intro h; rw [h,index_top] at hd; omega
  refine ⟨l,hl,exists_orbitMoverPartner m f (faith_coset_of_simple _ hh) t ht hgen K l 1 (d+1) hx e' ?_⟩
  rintro a (i | ⟨i,q⟩)
  · exact (ho a).symm
  · exact congrArg Subtype.val (he a i q)

end Erdos1160.SeedFourteen

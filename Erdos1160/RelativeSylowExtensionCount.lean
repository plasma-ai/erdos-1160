module

public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.SplitActionCount

/-!
# Extension counts with a prescribed subgroup over the quotient's binary part
-/

@[expose] public section

namespace Erdos1160

variable {P Q : Type} [Group P] [Group Q] (T H : Subgroup Q)

/-- An extension with a prescribed homomorphism onto one quotient factor and a
homomorphic lift of the other factor. -/
structure RelativeSylowExtension (f : P →* T) (E : Type) [Group E] where
  extension : GroupExtension f.ker E Q
  left : P →* E
  right : H →* E
  inl_eq : extension.inl = left.comp f.ker.subtype
  left_quotient : extension.rightHom.comp left = T.subtype.comp f
  right_quotient : extension.rightHom.comp right = H.subtype

namespace RelativeSylowExtension

variable {T H} {f : P →* T} {E E' : Type} [Group E] [Group E']
variable (d : RelativeSylowExtension T H f E)

/-- The conjugation action of the homomorphically lifted quotient factor. -/
noncomputable def rightAction : H →* MulAut f.ker :=
  d.extension.conjAct.comp d.right

private theorem left_conjAct (p : P) :
    d.extension.conjAct (d.left p) = MulAut.conjNormal p := by
  apply MulEquiv.ext
  intro x
  apply d.extension.inl_injective
  rw [d.extension.inl_conjAct_comm, d.inl_eq]
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, MulAut.conjNormal_apply,
    map_mul, map_inv]

noncomputable def factorSection (hf : Function.Surjective f) (z : Q → T × H)
    (hz : ∀ q, (z q).1.val * (z q).2.val = q) : d.extension.Section := by
  classical
  refine ⟨fun q => if q = 1 then 1 else
    d.left (Function.surjInv hf (z q).1) * d.right (z q).2, ?_⟩
  intro q
  by_cases hq : q = 1
  · simp [hq]
  · have ht := DFunLike.congr_fun d.left_quotient (Function.surjInv hf (z q).1)
    change d.extension.rightHom (d.left (Function.surjInv hf (z q).1)) =
      (f (Function.surjInv hf (z q).1)).val at ht
    rw [Function.surjInv_eq hf (z q).1] at ht
    have hh := DFunLike.congr_fun d.right_quotient (z q).2
    change d.extension.rightHom (d.right (z q).2) = (z q).2.val at hh
    change d.extension.rightHom (if q = 1 then 1 else
      d.left (Function.surjInv hf (z q).1) * d.right (z q).2) = q
    rw [ite_eq_right hq, map_mul, ht, hh]
    exact hz q

@[simp]
private theorem section_one (hf : Function.Surjective f) (z : Q → T × H)
    (hz : ∀ q, (z q).1.val * (z q).2.val = q) :
    d.factorSection hf z hz 1 = 1 := by
  classical
  simp [factorSection]

private theorem conjAct_section (hf : Function.Surjective f) (z : Q → T × H)
    (hz : ∀ q, (z q).1.val * (z q).2.val = q) (q : Q) (hq : q ≠ 1) :
    d.extension.conjAct (d.factorSection hf z hz q) =
      MulAut.conjNormal (Function.surjInv hf (z q).1) * d.rightAction (z q).2 := by
  classical
  change d.extension.conjAct (if q = 1 then 1 else
    d.left (Function.surjInv hf (z q).1) * d.right (z q).2) = _
  simp only [ite_eq_right hq, map_mul, d.left_conjAct, rightAction, MonoidHom.comp_apply]

/-- The action of the lifted factor and the section's multiplication data
determine the extension group once the first factor and its lift are fixed. -/
theorem mulEquiv_of_same_data (d' : RelativeSylowExtension T H f E')
    (hf : Function.Surjective f) (z : Q → T × H)
    (hz : ∀ q, (z q).1.val * (z q).2.val = q)
    (ha : d.rightAction = d'.rightAction)
    (hd : (d.factorSection hf z hz).factorSet = (d'.factorSection hf z hz).factorSet) :
    Nonempty (E ≃* E') := by
  apply (d.factorSection hf z hz).mulEquiv_of_same_data (d'.factorSection hf z hz)
    (d.section_one hf z hz) (d'.section_one hf z hz)
  · intro q hq
    rw [d.conjAct_section hf z hz q hq, d'.conjAct_section hf z hz q hq, ha]
  · intro q r _ _
    exact congrFun (congrFun hd q) r

end RelativeSylowExtension

/-- Count all extensions over a fixed first factor and a fixed map to its
quotient image. -/
theorem gWith_relativeSylowExtension_fixed_le [Finite P] [Finite Q]
    (f : P →* T) (hf : Function.Surjective f)
    (hTH : ∀ q : Q, ∃ t : T, ∃ h : H, t.val * h.val = q) (n : ℕ) :
    gWith (fun E => Nonempty (RelativeSylowExtension T H f E)) n ≤
      Nat.card (H →* MulAut f.ker) * Nat.card f.ker ^ (Nat.card Q ^ 2) := by
  classical
  let : Finite (MulAut f.ker) := Finite.of_injective
    (fun e : MulAut f.ker => (e : f.ker → f.ker)) DFunLike.coe_injective
  let : Finite (H →* MulAut f.ker) := Finite.of_injective
    (fun e : H →* MulAut f.ker => (e : H → MulAut f.ker)) DFunLike.coe_injective
  choose t h hmul using hTH
  let z (q : Q) := (t q, h q)
  let X := classesWith (fun E => Nonempty (RelativeSylowExtension T H f E)) n
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (d : RelativeSylowExtension T H f E),
      cls E = x.val := by
    obtain ⟨E, ⟨_, ⟨d⟩⟩, hE⟩ := x.property
    exact ⟨E, d, hE⟩
  choose E d hd using hrep
  let code (x : X) : (H →* MulAut f.ker) × (Q → Q → f.ker) :=
    ((d x).rightAction, ((d x).factorSection hf z hmul).factorSet)
  have hinj : Function.Injective code := by
    intro x y hxy
    have he := (d x).mulEquiv_of_same_data (d y) hf z hmul
      (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    exact Subtype.ext ((hd x).symm.trans (((cls_eq_iff _ _).2 he).trans (hd y)))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ((H →* MulAut f.ker) × (Q → Q → f.ker)) :=
      Nat.card_le_card_of_injective code hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, ← pow_mul, pow_two]

/-- Sum a bound for the prescribed-map fibers over all eligible maps from the
first factor to the quotient. -/
theorem gWith_relativeSylowExtension_le_of_fibers [Finite P] [Finite Q]
    (A : (P →* T) → Prop) (n B : ℕ)
    (hB : ∀ f : P →* T, Function.Surjective f → A f →
      gWith (fun E => Nonempty (RelativeSylowExtension T H f E)) n ≤ B) :
    gWith (fun E => ∃ f : P →* T, Function.Surjective f ∧ A f ∧
      Nonempty (RelativeSylowExtension T H f E)) n ≤ Nat.card T ^ Group.rank P * B := by
  classical
  let I := {f : P →* T // Function.Surjective f ∧ A f}
  let Y (f : I) := classesWith
    (fun E => Nonempty (RelativeSylowExtension T H f.val E)) n
  let X := classesWith (fun E => ∃ f : P →* T, Function.Surjective f ∧ A f ∧
    Nonempty (RelativeSylowExtension T H f E)) n
  have hcover (x : X) : ∃ f : I, x.val ∈ Y f := by
    obtain ⟨E, ⟨hE, f, hf, hA, hd⟩, hcls⟩ := x.property
    exact ⟨⟨f, hf, hA⟩, E, ⟨hE, hd⟩, hcls⟩
  let code (x : X) : (f : I) × Y f := ⟨(hcover x).choose, x.val, (hcover x).choose_spec⟩
  have hinj : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun z : (f : I) × Y f => z.2.val) h)
  let : Finite (P →* T) := Finite.of_injective
    (fun e : P →* T => (e : P → T)) DFunLike.coe_injective
  let : Fintype I := Fintype.ofFinite I
  let : ∀ f : I, Finite (Y f) := fun _ => classesWith_finite _ _
  have hI : Nat.card I ≤ Nat.card T ^ Group.rank P :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      card_monoidHom_le_card_pow_rank
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ((f : I) × Y f) := Nat.card_le_card_of_injective code hinj
    _ = ∑ f : I, Nat.card (Y f) := Nat.card_sigma
    _ ≤ ∑ _ : I, B := Finset.sum_le_sum fun f _ =>
      hB f.val f.property.1 f.property.2
    _ = Nat.card I * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hI

/-- The full section chart gives a uniform fibre bound at a fixed quotient. -/
theorem gWith_relativeSylowExtension_le [Finite P] [Finite Q]
    (hTH : ∀ q : Q, ∃ t : T, ∃ h : H, t.val * h.val = q)
    (A : (P →* T) → Prop) (n B : ℕ)
    (hB : ∀ f : P →* T, A f →
      Nat.card (H →* MulAut f.ker) * Nat.card f.ker ^ (Nat.card Q ^ 2) ≤ B) :
    gWith (fun E => ∃ f : P →* T, Function.Surjective f ∧ A f ∧
      Nonempty (RelativeSylowExtension T H f E)) n ≤ Nat.card T ^ Group.rank P * B :=
  gWith_relativeSylowExtension_le_of_fibers (T := T) (H := H) A n B
    (fun f hf ha => (gWith_relativeSylowExtension_fixed_le (T := T) (H := H) f hf hTH n).trans
      (hB f ha))

end Erdos1160

/-- info: 'Erdos1160.gWith_relativeSylowExtension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_relativeSylowExtension_le

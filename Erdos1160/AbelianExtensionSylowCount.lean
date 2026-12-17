module

public import Erdos1160.AbelianExtensionTransfer
public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.PrimeExtensionRelatorCode

/-!
# Counting extensions with an abelian kernel

An action on the kernel and a triangular relator code over a subgroup of coprime
index determine the extension. The action cover can account for changes of the
kernel identification.
-/

@[expose] public section

namespace Erdos1160

open PrimePresentation

private theorem quotientAction_changeKernel {N E Q : Type} [CommGroup N] [Group E] [Group Q]
    (e : MulAut N) (S : GroupExtension N E Q) :
    (changeKernel e.symm S).quotientAction =
      (MulAut.conj e).toMonoidHom.comp S.quotientAction := by
  ext q n
  obtain ⟨x, rfl⟩ := S.rightHom_surjective q
  let T := changeKernel e.symm S
  change T.quotientAction (T.rightHom x) n = ((MulAut.conj e) (S.quotientAction (S.rightHom x))) n
  rw [T.quotientAction_apply, S.quotientAction_apply]
  apply T.inl_injective
  rw [T.inl_conjAct_comm]
  change x * S.inl (e.symm n) * x⁻¹ = S.inl (e.symm (e (S.conjAct x (e.symm n))))
  rw [← S.inl_conjAct_comm, e.symm_apply_apply]

private theorem restrict_conjAct {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (P : Subgroup Q) (x : P.comap S.rightHom) :
    (S.restrict P).conjAct x = S.conjAct x := by
  ext n
  apply S.inl_injective
  rw [S.inl_conjAct_comm]
  have h := congrArg Subtype.val ((S.restrict P).inl_conjAct_comm (e := x) (n := n))
  simpa only [GroupExtension.restrict_inl_coe, Subgroup.coe_mul, Subgroup.coe_inv] using h

/-- An action cover for the quotient actions satisfying a predicate and a
prime-power subgroup of coprime index bound the corresponding extensions. -/
theorem gWith_abelian_extension_le_of_action_cover_of_predicate
    (N Q : Type) [CommGroup N] [Finite N] [Group Q] [Finite Q]
    {p n : ℕ} [Fact p.Prime] (P : Subgroup Q) (hP : Nat.card P = p ^ n)
    (hIndex : (Nat.card N).Coprime P.index) (D : (Q →* MulAut N) → Prop) (A : Set (Q →* MulAut N))
    (hCover : ∀ (E : FiniteGrp.{0}) (S : GroupExtension N E Q), D S.quotientAction →
      ∃ e : MulAut N, (MulAut.conj e).toMonoidHom.comp S.quotientAction ∈ A) :
    gWith (fun E => ∃ S : GroupExtension N E Q, D S.quotientAction) (Nat.card N * Nat.card Q) ≤
      Nat.card A * Nat.card N ^ (n + 1).choose 2 := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (Q →* MulAut N) :=
    Finite.of_injective (fun f : Q →* MulAut N => (f : Q → MulAut N)) DFunLike.coe_injective
  let X := classesWith (fun E => ∃ S : GroupExtension N E Q, D S.quotientAction) (Nat.card N * Nat.card Q)
  obtain ⟨t⟩ := exists_triangularTuple hP
  have hp : p.Prime := Fact.out
  obtain ⟨c⟩ := exists_primeRelatorWords hp.pos t
  have hrep (z : X) :
      ∃ E : FiniteGrp.{0}, ∃ S : GroupExtension N E Q, S.quotientAction ∈ A ∧ cls E = z.val := by
    obtain ⟨E, ⟨_, S, hD⟩, hcls⟩ := z.property
    obtain ⟨e, he⟩ := hCover E S hD
    exact ⟨E, changeKernel e.symm S, by rwa [quotientAction_changeKernel e S], hcls⟩
  let E (z : X) := (hrep z).choose
  let S (z : X) := (hrep z).choose_spec.choose
  let R (z : X) := (S z).restrict P
  let l (z : X) (j : Fin n) := ((R z).rightHom_surjective (t.generator j)).choose
  have hl (z : X) (j : Fin n) : (R z).rightHom (l z j) = t.generator j :=
    ((R z).rightHom_surjective (t.generator j)).choose_spec
  have hlact (z : X) (j : Fin n) :
      (R z).conjAct (l z j) = (S z).quotientAction (t.generator j : Q) := by
    rw [← hl, GroupExtension.restrict_rightHom_coe, GroupExtension.quotientAction_apply]
    exact restrict_conjAct (S z) P (l z j)
  let code (z : X) : A × ExtensionRelatorCode N n :=
    (⟨(S z).quotientAction, (hrep z).choose_spec.choose_spec.1⟩,
      extensionRelatorCode c (R z) (l z))
  have hinj : Function.Injective code := by
    intro x y he
    have hAction : (S x).quotientAction = (S y).quotientAction :=
      congrArg (fun u : A × ExtensionRelatorCode N n => u.1.val) he
    have hCode := congrArg Prod.snd he
    obtain ⟨e⟩ := extension_equiv_of_eq_relatorCode hp.pos hP c (R x) (R y) (l x) (l y)
      (hl x) (hl y) (fun j => by rw [hlact, hlact, hAction]) hCode
    obtain ⟨e'⟩ := GroupExtension.equiv_of_equiv_restrict hAction P hIndex e
    apply Subtype.ext
    exact (hrep x).choose_spec.choose_spec.2.symm.trans
      (((cls_eq_iff (E x) (E y)).mpr ⟨e'.toMulEquiv⟩).trans (hrep y).choose_spec.choose_spec.2)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (A × ExtensionRelatorCode N n) := Nat.card_le_card_of_injective code hinj
    _ = _ := by rw [Nat.card_prod, card_extensionRelatorCode]

/-- An action cover and a prime-power subgroup of coprime index bound the number of extensions. -/
theorem gWith_abelian_extension_le_of_action_cover (N Q : Type) [CommGroup N] [Finite N] [Group Q]
    [Finite Q] {p n : ℕ} [Fact p.Prime] (P : Subgroup Q) (hP : Nat.card P = p ^ n)
    (hIndex : (Nat.card N).Coprime P.index) (A : Set (Q →* MulAut N))
    (hCover : ∀ (E : FiniteGrp.{0}) (S : GroupExtension N E Q),
      ∃ e : MulAut N, (MulAut.conj e).toMonoidHom.comp S.quotientAction ∈ A) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      Nat.card A * Nat.card N ^ (n + 1).choose 2 := by
  have h := gWith_abelian_extension_le_of_action_cover_of_predicate N Q P hP hIndex
    (fun _ => True) A (fun E S _ => hCover E S)
  have hP' : (fun E : FiniteGrp.{0} => ∃ _ : GroupExtension N E Q, True) =
      (fun E : FiniteGrp.{0} => Nonempty (GroupExtension N E Q)) := by
    funext E
    exact propext ⟨fun ⟨S, _⟩ => ⟨S⟩, fun ⟨S⟩ => ⟨S, trivial⟩⟩
  simpa only [hP'] using h

end Erdos1160

/--
info: 'Erdos1160.gWith_abelian_extension_le_of_action_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelian_extension_le_of_action_cover

/-- info: 'Erdos1160.gWith_abelian_extension_le_of_action_cover_of_predicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelian_extension_le_of_action_cover_of_predicate

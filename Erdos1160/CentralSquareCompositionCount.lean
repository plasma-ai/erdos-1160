module

public import Erdos1160.CentralSquareGroupCount
import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Normalized square values for central first layers

The abelian kernel is indexed by a composition of its order exponent. Changing a lift
by a central kernel element changes its square by a kernel square. A fixed representative
of each square class therefore suffices for the lift squares.
-/

@[expose] public section

open CategoryTheory Subgroup
open scoped commutatorElement

namespace Erdos1160

private abbrev CompositionKernel {t : ℕ} (c : Composition t) :=
  (i : Fin c.length) → Multiplicative (ZMod (2 ^ c.blocksFun i))

private theorem exists_compositionKernel (t : ℕ) (A : FiniteGrp.{0}) (hA : Nat.card A = 2 ^ t)
    (hab : IsAbelian A) : ∃ c : Composition t, Nonempty (A ≃* CompositionKernel c) := by
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := hab }
  obtain ⟨ι, _, f, hf, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  have hprod : ∏ i, f i = 2 ^ t := by
    rw [← hA, Nat.card_congr e.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : NeZero (f i) := ⟨by have := hf i; omega⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hpow : ∀ i, ∃ a ≤ t, f i = 2 ^ a := fun i =>
    (Nat.dvd_prime_pow Nat.prime_two).1 (hprod ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i))
  choose a _ hfa using hpow
  have ha (i : ι) : 0 < a i := by
    by_contra! hi
    have := hf i
    rw [hfa i, Nat.eq_zero_of_le_zero hi, pow_zero] at this
    omega
  have hsum : ∑ i, a i = t := by
    apply Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
    change (2 : ℕ) ^ (∑ i, a i) = 2 ^ t
    rw [← Finset.prod_pow_eq_pow_sum]
    simpa only [hfa] using hprod
  let σ := Fintype.equivFin ι
  let b (j : Fin (Fintype.card ι)) := a (σ.symm j)
  have hb : ∑ j, b j = t := by
    rw [← hsum]
    exact Equiv.sum_comp σ.symm a
  let c : Composition t :=
    ⟨List.ofFn b, by simpa only [List.forall_mem_ofFn_iff] using fun j => ha (σ.symm j),
      (List.sum_ofFn (f := b)).trans hb⟩
  let τ : ι ≃ Fin c.length := σ.trans (finCongr (List.length_ofFn (f := b)).symm)
  let reindex : ((i : ι) → Multiplicative (ZMod (f i))) ≃*
      ((j : Fin c.length) → Multiplicative (ZMod (f (τ.symm j)))) :=
    { Equiv.piCongrLeft' (fun i => Multiplicative (ZMod (f i))) τ with
      map_mul' := fun _ _ => rfl }
  refine ⟨c, ⟨e.trans (reindex.trans (MulEquiv.piCongrRight fun j => ?_))⟩⟩
  have heq : f (τ.symm j) = 2 ^ c.blocksFun j := by
    rw [hfa]
    congr 1
    exact (List.get_ofFn b j).symm
  exact AddEquiv.toMultiplicative (ZMod.ringEquivCongr heq).toAddEquiv

private abbrev SquareTorsion (A : Type*) [Group A] := {a : A // a ^ 2 = 1}

private abbrev SquareRange (A : Type*) [CommGroup A] : Subgroup A := (powMonoidHom 2).range

private noncomputable def squareRepresentative (A : Type*) [CommGroup A]
    (q : A ⧸ SquareRange A) : A :=
  (QuotientGroup.mk'_surjective (SquareRange A) q).choose

private theorem squareRepresentative_spec (A : Type*) [CommGroup A]
    (q : A ⧸ SquareRange A) :
    QuotientGroup.mk' (SquareRange A) (squareRepresentative A q) = q :=
  (QuotientGroup.mk'_surjective (SquareRange A) q).choose_spec

private theorem card_squareQuotient (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (A ⧸ SquareRange A) = Nat.card (SquareTorsion A) := by
  change Nat.card (A ⧸ (powMonoidHom 2 : A →* A).range) =
    Nat.card (powMonoidHom 2 : A →* A).ker
  rw [← index_eq_card]
  have h := ((powMonoidHom 2 : A →* A).range).card_mul_index.trans
    (card_ker_mul_card_range (powMonoidHom 2 : A →* A)).symm
  rw [mul_comm (Nat.card (powMonoidHom 2 : A →* A).ker)] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

private abbrev CentralSquareModel (t s : ℕ) :=
  {c : Composition t // Nat.card (SquareTorsion (CompositionKernel c)) = 2 ^ (t - s)}

private abbrev CentralSquareCoefficients (d : ℕ) (A : Type*) [CommGroup A] :=
  (Fin d → (A ⧸ SquareRange A)) × (CentralSquarePair d → SquareTorsion A)

private abbrev CentralSquareCode (d t s : ℕ) :=
  (m : CentralSquareModel t s) × CentralSquareCoefficients d (CompositionKernel m.1)

private structure CentralSquarePresentation (d t s : ℕ) (G : FiniteGrp.{0}) where
  model : CentralSquareModel t s
  lift : FreeGroup (Fin d) →* G
  lift_surjective : Function.Surjective lift
  kernel_le : lift.ker ≤ FreeExponentTwoLayer d
  layer_map : (FreeExponentTwoLayer d).map lift = exponentTwoLayer ⊤
  layer_central : exponentTwoLayer (⊤ : Subgroup G) ≤ center G
  layer_equiv : exponentTwoLayer (⊤ : Subgroup G) ≃* CompositionKernel model.1
  normalized : ∀ i : Fin d, ∀ h : lift (FreeGroup.of i ^ 2) ∈ exponentTwoLayer ⊤,
    let a := layer_equiv ⟨lift (FreeGroup.of i ^ 2), h⟩
    squareRepresentative _ (QuotientGroup.mk' (SquareRange _) a) = a

private theorem exists_adjusted_square {G A : Type*} [Group G] [CommGroup A]
    {K : Subgroup G} [K.Normal] (hc : K ≤ center G) (e : K ≃* A) (x : G) (hx : x ^ 2 ∈ K) :
    ∃ y : G, QuotientGroup.mk' K y = QuotientGroup.mk' K x ∧ ∃ hy : y ^ 2 ∈ K,
      let a := e ⟨y ^ 2, hy⟩
      squareRepresentative A (QuotientGroup.mk' (SquareRange A) a) = a := by
  let q := QuotientGroup.mk' (SquareRange A)
  let a := e ⟨x ^ 2, hx⟩
  let b := squareRepresentative A (q a)
  have hb : q b = q a := squareRepresentative_spec A (q a)
  have hk : a⁻¹ * b ∈ SquareRange A := by
    apply (QuotientGroup.eq_one_iff (a⁻¹ * b)).mp
    change q (a⁻¹ * b) = 1
    rw [map_mul, map_inv, hb, inv_mul_cancel]
  obtain ⟨u, hu⟩ := hk
  let z : K := e.symm u
  let y := x * (z : G)
  have hq : QuotientGroup.mk' K y = QuotientGroup.mk' K x := by
    rw [show y = x * (z : G) from rfl, map_mul,
      show QuotientGroup.mk' K (z : G) = 1 from (QuotientGroup.eq_one_iff _).mpr z.2, mul_one]
  have hcomm : Commute x (z : G) := mem_center_iff.mp (hc z.2) x
  have hpow : y ^ 2 = x ^ 2 * (z : G) ^ 2 := hcomm.mul_pow 2
  have hy : y ^ 2 ∈ K := hpow ▸ K.mul_mem hx (K.pow_mem z.2 2)
  have hey : e ⟨y ^ 2, hy⟩ = b := by
    have heq : (⟨y ^ 2, hy⟩ : K) = (⟨x ^ 2, hx⟩ : K) * z ^ 2 := Subtype.ext hpow
    rw [heq, map_mul, map_pow, MulEquiv.apply_symm_apply]
    change a * u ^ 2 = b
    change u ^ 2 = a⁻¹ * b at hu
    rw [hu, mul_inv_cancel_left]
  refine ⟨y, hq, hy, ?_⟩
  change squareRepresentative A (q (e ⟨y ^ 2, hy⟩)) = e ⟨y ^ 2, hy⟩
  rw [hey, hb]

private theorem exists_centralSquarePresentation (d t s : ℕ) (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ (d + t)) (hr : Group.rank G = d)
    (h : HasCentralSquaresOfThirdLayerOrder s G) : Nonempty (CentralSquarePresentation d t s G) := by
  let F := FreeGroup (Fin d)
  let R := FreeExponentTwoLayer d
  let K := exponentTwoLayer (⊤ : Subgroup G)
  have hp := IsPGroup.of_card hG
  have hKindex : K.index = 2 ^ d :=
    (index_exponentTwoLayer_top_of_isPGroup hp).trans (congrArg (2 ^ ·) hr)
  have hKcard : Nat.card K = 2 ^ t := by
    have hc := K.card_mul_index
    rw [hKindex, hG, pow_add, mul_comm (2 ^ d)] at hc
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos d) hc
  have hab : IsAbelian (FiniteGrp.of K) := by
    intro a b
    exact Subtype.ext (mem_center_iff.mp (h.1 b.property) (a : K).1)
  obtain ⟨m, ⟨e⟩⟩ := exists_compositionKernel t (FiniteGrp.of K) hKcard hab
  have hetwo : Nat.card (SquareTorsion (CompositionKernel m)) = 2 ^ (t - s) := by
    let etwo : SquareTorsion K ≃ SquareTorsion (CompositionKernel m) := e.toEquiv.subtypeEquiv (fun a => by
      change a ^ 2 = 1 ↔ e a ^ 2 = 1
      rw [← map_pow, ← map_one e, e.injective.eq_iff]
      rfl)
    exact (Nat.card_congr etwo).symm.trans (centralSubgroup_squareKernel_card h.1 hKcard h.2).2
  obtain ⟨q⟩ : Nonempty ((G ⧸ K) ≃* Multiplicative (Fin d → ZMod 2)) := by
    rw [← hr]
    exact exists_exponentTwoLayerQuotient_mulEquiv_rank hp
  let b := Pi.basisFun (ZMod 2) (Fin d)
  obtain ⟨x, _, hx⟩ := exists_generators_lifting_binary_basis hp q b
  choose y hyq hysq hynorm using fun i => exists_adjusted_square h.1 e (x i)
    (square_mem_exponentTwoLayer (mem_top (x i)))
  have hy := closure_eq_top_of_lifts_binary_basis hp q b y (by
    intro i
    change q (QuotientGroup.mk' K (y i)) = _
    rw [hyq, hx])
  let f : F →* G := FreeGroup.lift y
  have hf : Function.Surjective f := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hy
  have hmap : R.map f = K := by
    change (exponentTwoLayer (⊤ : Subgroup F)).map f = _
    rw [exponentTwoLayer_map _ f hf, map_top_of_surjective f hf]
  have hcomap_index : (K.comap f).index = 2 ^ d := (index_comap_of_surjective K hf).trans hKindex
  let _ : (K.comap f).FiniteIndex := ⟨hcomap_index ▸ (Nat.two_pow_pos d).ne'⟩
  have hReq : R = K.comap f :=
    eq_of_index_dvd_index (map_le_iff_le_comap.mp hmap.le)
      (by rw [exponentTwoLayer_freeGroup_index d, hcomap_index])
  have hker : f.ker ≤ R := by
    rw [hReq]
    intro g hg
    change f g ∈ K
    rw [MonoidHom.mem_ker.mp hg]
    exact K.one_mem
  refine ⟨⟨⟨m, hetwo⟩, f, hf, hker, hmap, h.1, e, ?_⟩⟩
  intro i hi
  have heq : f (FreeGroup.of i ^ 2) = y i ^ 2 := by
    rw [map_pow, FreeGroup.lift_apply_of]
  simpa only [heq] using hynorm i

private def CentralSquarePresentation.restrict {d t s : ℕ} {G : FiniteGrp.{0}}
    (p : CentralSquarePresentation d t s G) :
    FreeExponentTwoLayer d →* exponentTwoLayer (⊤ : Subgroup G) :=
  (p.lift.comp (FreeExponentTwoLayer d).subtype).codRestrict _ fun a =>
    p.layer_map ▸ mem_map_of_mem p.lift a.2

private noncomputable def CentralSquarePresentation.relMap {d t s : ℕ} {G : FiniteGrp.{0}}
    (p : CentralSquarePresentation d t s G) :
    FreeExponentTwoLayer d →* CompositionKernel p.model.1 :=
  p.layer_equiv.toMonoidHom.comp p.restrict

private theorem CentralSquarePresentation.relMap_conj {d t s : ℕ} {G : FiniteGrp.{0}}
    (p : CentralSquarePresentation d t s G) (a : FreeGroup (Fin d)) (r : FreeExponentTwoLayer d) :
    p.relMap ⟨a * r * a⁻¹, (inferInstance : (FreeExponentTwoLayer d).Normal).conj_mem r r.2 a⟩ =
      p.relMap r := by
  apply congrArg p.layer_equiv
  apply Subtype.ext
  change p.lift (a * r * a⁻¹) = p.lift r
  have hc : Commute (p.lift a) (p.lift r) :=
    mem_center_iff.mp (p.layer_central (p.restrict r).property) _
  rw [map_mul, map_mul, map_inv, hc.eq, mul_inv_cancel_right]

private theorem CentralSquarePresentation.relMap_eq_one_iff {d t s : ℕ} {G : FiniteGrp.{0}}
    (p : CentralSquarePresentation d t s G) (r : FreeExponentTwoLayer d) :
    p.relMap r = 1 ↔ (r : FreeGroup (Fin d)) ∈ p.lift.ker := by
  change p.layer_equiv (p.restrict r) = 1 ↔ p.lift r = 1
  rw [← map_one p.layer_equiv, p.layer_equiv.injective.eq_iff]
  exact Subtype.ext_iff

private noncomputable def CentralSquarePresentation.coefficients {d t s : ℕ} {G : FiniteGrp.{0}}
    (p : CentralSquarePresentation d t s G) :
    CentralSquareCoefficients d (CompositionKernel p.model.1) :=
  (fun i => QuotientGroup.mk' (SquareRange _) (p.relMap (freeExponentTwoSquare i)), fun i => ⟨p.relMap (freeExponentTwoCommutator i), by
    have h : p.restrict (freeExponentTwoCommutator i) ^ 2 = 1 := by
      apply Subtype.ext
      change p.lift ⁅FreeGroup.of i.1.1, FreeGroup.of i.1.2⁆ ^ 2 = 1
      rw [map_commutatorElement]
      exact commutator_sq_eq_one_of_central_exponentTwoLayer p.layer_central _ _
    change p.layer_equiv (p.restrict (freeExponentTwoCommutator i)) ^ 2 = 1
    rw [← map_pow, h, map_one]⟩)

private noncomputable def CentralSquarePresentation.code {d t s : ℕ} {G : FiniteGrp.{0}}
    (p : CentralSquarePresentation d t s G) : CentralSquareCode d t s :=
  ⟨p.model, p.coefficients⟩

private theorem centralSquarePresentation_mulEquiv_of_code_eq {d t s : ℕ} {G H : FiniteGrp.{0}}
    (p : CentralSquarePresentation d t s G) (q : CentralSquarePresentation d t s H)
    (h : p.code = q.code) : Nonempty (G ≃* H) := by
  have hc : p.model = q.model := congrArg Sigma.fst h
  rcases p with ⟨m, f, hf, hfker, hfmap, hfcenter, e, hfnorm⟩
  rcases q with ⟨m', g, hg, hgker, hgmap, hgcenter, e', hgnorm⟩
  change m = m' at hc
  subst m'
  let p : CentralSquarePresentation d t s G := ⟨m, f, hf, hfker, hfmap, hfcenter, e, hfnorm⟩
  let q : CentralSquarePresentation d t s H := ⟨m, g, hg, hgker, hgmap, hgcenter, e', hgnorm⟩
  change p.code = q.code at h
  have h' : p.coefficients = q.coefficients := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hrel : p.relMap = q.relMap := freeExponentTwoLayer_hom_ext p.relMap_conj q.relMap_conj
    (fun i => by
      have heq := congrArg (squareRepresentative (CompositionKernel m.1))
        (congrFun (congrArg Prod.fst h') i)
      exact ((p.normalized i _).symm.trans heq).trans (q.normalized i _))
    (fun i => congrArg Subtype.val (congrFun (congrArg Prod.snd h') i))
  have hker : f.ker = g.ker := by
    ext x
    constructor
    · intro hx
      let a : FreeExponentTwoLayer d := ⟨x, hfker hx⟩
      exact (q.relMap_eq_one_iff a).mp
        ((DFunLike.congr_fun hrel a).symm.trans ((p.relMap_eq_one_iff a).mpr hx))
    · intro hx
      let a : FreeExponentTwoLayer d := ⟨x, hgker hx⟩
      exact (p.relMap_eq_one_iff a).mp
        ((DFunLike.congr_fun hrel a).trans ((q.relMap_eq_one_iff a).mpr hx))
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg))⟩

private theorem card_centralSquareCode_le (d t s : ℕ) :
    Nat.card (CentralSquareCode d t s) ≤
      2 ^ (t - 1) * 2 ^ ((d + d.choose 2) * (t - s)) := by
  classical
  let _ := Fintype.ofFinite (CentralSquareModel t s)
  let B := 2 ^ ((d + d.choose 2) * (t - s))
  have h (m : CentralSquareModel t s) :
      Nat.card (CentralSquareCoefficients d (CompositionKernel m.1)) ≤ B := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, card_squareQuotient, m.2]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_comm (d + d.choose 2), mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_centralSquarePair_le d)) _
  calc
    Nat.card (CentralSquareCode d t s) =
        ∑ m : CentralSquareModel t s, Nat.card (CentralSquareCoefficients d (CompositionKernel m.1)) :=
      Nat.card_sigma
    _ ≤ ∑ _m : CentralSquareModel t s, B := Finset.sum_le_sum fun m _ => h m
    _ = Nat.card (CentralSquareModel t s) * B := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      exact (Finite.card_subtype_le _).trans_eq (by rw [Nat.card_eq_fintype_card, composition_card])

/-- Both lift squares and commutators have a number of choices given by the kernel 2-torsion. -/
theorem rank_centralSquares_normalized_classes_le (d t s : ℕ) :
    gWith (fun G => Group.rank G = d ∧ HasCentralSquaresOfThirdLayerOrder s G) (2 ^ (d + t)) ≤
      2 ^ (t - 1) * 2 ^ ((d + d.choose 2) * (t - s)) := by
  classical
  let C := classesWith (fun G => Group.rank G = d ∧ HasCentralSquaresOfThirdLayerOrder s G) (2 ^ (d + t))
  let group (x : C) := x.property.choose
  have hgroup (x : C) := x.property.choose_spec
  let presentation (x : C) := Classical.choice (exists_centralSquarePresentation d t s (group x)
    (hgroup x).1.1 (hgroup x).1.2.1 (hgroup x).1.2.2)
  let code (x : C) := (presentation x).code
  have hi : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    have he := centralSquarePresentation_mulEquiv_of_code_eq (presentation x) (presentation y) h
    exact (hgroup x).2.symm.trans (((cls_eq_iff _ _).mpr he).trans (hgroup y).2)
  have hc : Nat.card C ≤ Nat.card (CentralSquareCode d t s) := Nat.card_le_card_of_injective code hi
  rw [Nat.card_coe_set_eq] at hc
  exact hc.trans (card_centralSquareCode_le d t s)

end Erdos1160

/-- info: 'Erdos1160.rank_centralSquares_normalized_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_centralSquares_normalized_classes_le

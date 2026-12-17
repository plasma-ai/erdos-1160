module

public import Erdos1160.AbelianCount
public import Erdos1160.CentralSquareFreeRelations
public import Erdos1160.CentralSquareKernel
public import Erdos1160.ExponentTwoFreeGroupIndex
public import Erdos1160.RankTwoGroup

@[expose] public section

open CategoryTheory Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- The first lower exponent-two layer is central and the second has order `2 ^ s`. -/
def HasCentralSquaresOfThirdLayerOrder (s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (⊤ : Subgroup G) ≤ center G ∧
    Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s

private abbrev CyclicProductParameters (t : ℕ) :=
  (r : Fin (t + 1)) × (Fin r → Fin (t + 1))

private abbrev SquareTorsion (A : Type*) [Group A] := {a : A // a ^ 2 = 1}

private abbrev CentralSquareModel (t s : ℕ) :=
  {m : CyclicProductParameters t // Nat.card (cyclicProduct t m) = 2 ^ t ∧
    Nat.card (SquareTorsion (cyclicProduct t m)) = 2 ^ (t - s)}

private abbrev CentralSquareCoefficients (d : ℕ) (A : Type*) [Group A] :=
  (Fin d → A) × (CentralSquarePair d → SquareTorsion A)

private abbrev CentralSquareCode (d t s : ℕ) :=
  (m : CentralSquareModel t s) × CentralSquareCoefficients d (cyclicProduct t m.1)

private structure CentralSquarePresentation (d t s : ℕ) (G : FiniteGrp.{0}) where
  model : CentralSquareModel t s
  lift : FreeGroup (Fin d) →* G
  lift_surjective : Function.Surjective lift
  kernel_le : lift.ker ≤ FreeExponentTwoLayer d
  layer_map : (FreeExponentTwoLayer d).map lift = exponentTwoLayer ⊤
  layer_central : exponentTwoLayer (⊤ : Subgroup G) ≤ center G
  layer_equiv : exponentTwoLayer (⊤ : Subgroup G) ≃* cyclicProduct t model.1

private theorem exists_centralSquarePresentation (d t s : ℕ) (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ (d + t)) (hr : Group.rank G = d)
    (h : HasCentralSquaresOfThirdLayerOrder s G) : Nonempty (CentralSquarePresentation d t s G) := by
  let F := FreeGroup (Fin d)
  let R := FreeExponentTwoLayer d
  let K := exponentTwoLayer (⊤ : Subgroup G)
  obtain ⟨S, hS, hgen⟩ := Group.rank_spec G
  let eS : S ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS, hr])
  let x : Fin d → G := Subtype.val ∘ eS.symm
  have hx : closure (Set.range x) = ⊤ := by
    change closure (Set.range ((Subtype.val : S → G) ∘ eS.symm)) = ⊤
    rw [Set.range_comp, eS.symm.surjective.range_eq, Set.image_univ, Subtype.range_coe, hgen]
  let f : F →* G := FreeGroup.lift x
  have hf : Function.Surjective f := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hx
  have hmap : R.map f = K := by
    change (exponentTwoLayer (⊤ : Subgroup F)).map f = _
    rw [exponentTwoLayer_map _ f hf, map_top_of_surjective f hf]
  have hKindex : K.index = 2 ^ d :=
    (index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hG)).trans (congrArg (2 ^ ·) hr)
  have hKcard : Nat.card K = 2 ^ t := by
    have hc := K.card_mul_index
    rw [hKindex, hG, pow_add, mul_comm (2 ^ d)] at hc
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos d) hc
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
  have hab : IsAbelian (FiniteGrp.of K) := by
    intro a b
    exact Subtype.ext (mem_center_iff.mp (h.1 b.property) (a : K).1)
  obtain ⟨m, ⟨e⟩⟩ := exists_cyclicProduct t (FiniteGrp.of K) hKcard hab
  have hmodel := (Nat.card_congr e.toEquiv).symm.trans hKcard
  have hetwo : Nat.card (SquareTorsion (cyclicProduct t m)) = 2 ^ (t - s) := by
    let etwo : SquareTorsion K ≃ SquareTorsion (cyclicProduct t m) := e.toEquiv.subtypeEquiv (fun a => by
      change a ^ 2 = 1 ↔ e a ^ 2 = 1
      rw [← map_pow, ← map_one e, e.injective.eq_iff]
      rfl)
    exact (Nat.card_congr etwo).symm.trans (centralSubgroup_squareKernel_card h.1 hKcard h.2).2
  exact ⟨⟨⟨m, hmodel, hetwo⟩, f, hf, hker, hmap, h.1, e⟩⟩

private def CentralSquarePresentation.restrict {d t s : ℕ} {G : FiniteGrp.{0}}
    (p : CentralSquarePresentation d t s G) :
    FreeExponentTwoLayer d →* exponentTwoLayer (⊤ : Subgroup G) :=
  (p.lift.comp (FreeExponentTwoLayer d).subtype).codRestrict _ fun a =>
    p.layer_map ▸ mem_map_of_mem p.lift a.2

private noncomputable def CentralSquarePresentation.relMap {d t s : ℕ} {G : FiniteGrp.{0}}
    (p : CentralSquarePresentation d t s G) :
    FreeExponentTwoLayer d →* cyclicProduct t p.model.1 :=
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
    CentralSquareCoefficients d (cyclicProduct t p.model.1) :=
  (fun i => p.relMap (freeExponentTwoSquare i), fun i => ⟨p.relMap (freeExponentTwoCommutator i), by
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
  rcases p with ⟨m, f, hf, hfker, hfmap, hfcenter, e⟩
  rcases q with ⟨m', g, hg, hgker, hgmap, hgcenter, e'⟩
  change m = m' at hc
  subst m'
  let p : CentralSquarePresentation d t s G := ⟨m, f, hf, hfker, hfmap, hfcenter, e⟩
  let q : CentralSquarePresentation d t s H := ⟨m, g, hg, hgker, hgmap, hgcenter, e'⟩
  change p.code = q.code at h
  have h' : p.coefficients = q.coefficients := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hrel : p.relMap = q.relMap := freeExponentTwoLayer_hom_ext p.relMap_conj q.relMap_conj
    (fun i => congrFun (congrArg Prod.fst h') i)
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

private theorem card_centralSquareModel_le (t s : ℕ) :
    Nat.card (CentralSquareModel t s) ≤ (t + 1) ^ (t + 1) := by
  classical
  apply (Finite.card_subtype_le _).trans
  rw [Nat.card_sigma]
  calc
    _ = ∑ r : Fin (t + 1), (t + 1) ^ (r : ℕ) := by simp
    _ ≤ ∑ _r : Fin (t + 1), (t + 1) ^ t :=
      Finset.sum_le_sum fun r _ => Nat.pow_le_pow_right (by omega) (by omega)
    _ = _ := by simp [pow_succ, mul_comm]

private theorem card_centralSquareCode_le (d t s : ℕ) :
    Nat.card (CentralSquareCode d t s) ≤
      (t + 1) ^ (t + 1) * 2 ^ (d * t + d.choose 2 * (t - s)) := by
  classical
  let _ := Fintype.ofFinite (CentralSquareModel t s)
  let B := 2 ^ (d * t + d.choose 2 * (t - s))
  have h (m : CentralSquareModel t s) :
      Nat.card (CentralSquareCoefficients d (cyclicProduct t m.1)) ≤ B := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, m.2.1, m.2.2]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.add_le_add (by rw [mul_comm t d])
      ((Nat.mul_le_mul_left _ (card_centralSquarePair_le d)).trans (by rw [mul_comm (t - s)]))
  calc
    Nat.card (CentralSquareCode d t s) =
        ∑ m : CentralSquareModel t s, Nat.card (CentralSquareCoefficients d (cyclicProduct t m.1)) :=
      Nat.card_sigma
    _ ≤ ∑ _m : CentralSquareModel t s, B := Finset.sum_le_sum fun m _ => h m
    _ = Nat.card (CentralSquareModel t s) * B := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_centralSquareModel_le t s)

/-- For central first layers, the independent commutator values come from
the 2-torsion of the kernel. No automorphism quotient is needed for this bound. -/
theorem rank_centralSquares_thirdLayer_classes_le (d t s : ℕ) :
    gWith (fun G => Group.rank G = d ∧ HasCentralSquaresOfThirdLayerOrder s G) (2 ^ (d + t)) ≤
      (t + 1) ^ (t + 1) * 2 ^ (d * t + d.choose 2 * (t - s)) := by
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

/-- info: 'Erdos1160.rank_centralSquares_thirdLayer_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_centralSquares_thirdLayer_classes_le

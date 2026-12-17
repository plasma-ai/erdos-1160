module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.RestrictedKernelCount
public import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Counts with a normal Hall subgroup
-/

@[expose] public section

open CategoryTheory MulAction SemidirectProduct

namespace Erdos1160

/-- A finite group has a normal subgroup of order b with the specified property. -/
def HasNormalSubgroupWith (R : FiniteGrp.{0} → Prop) (b : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ R (FiniteGrp.of N) ∧ Nat.card N = b

/-- A finite group has a normal abelian subgroup of order b. -/
def HasNormalAbelian (b : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasNormalSubgroupWith IsAbelian b G

/-- A homomorphism is determined by its values on generators. -/
theorem card_monoidHom_le_pow_rank {P Q : Type*} [Group P] [Finite P]
    [Group Q] [Finite Q] :
    Nat.card (P →* Q) ≤ Nat.card Q ^ Group.rank P := by
  classical
  obtain ⟨T, hT, hgen⟩ := Group.rank_spec P
  let f (φ : P →* Q) : T → Q := fun t => φ t
  have hf : Function.Injective f := by
    intro φ ψ he
    exact MonoidHom.eq_of_eqOn_dense hgen fun t ht => congrFun he ⟨t, ht⟩
  have hcard : Nat.card T = Group.rank P := by simpa [Nat.card_eq_fintype_card] using hT
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by rw [Nat.card_fun, hcard])

/-- Conjugation puts a prime-power image into any chosen Sylow subgroup. -/
theorem exists_conj_hom_into_sylow {P A : Type*} [Group P] [Group A] [Finite A]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) (S : Sylow p A) (φ : P →* A) :
    ∃ (ψ : P →* S) (e : A),
      S.toSubgroup.subtype.comp ψ = (MulAut.conj e).toMonoidHom.comp φ := by
  have hφ : IsPGroup p φ.range := hP.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  obtain ⟨T, hT⟩ := hφ.exists_le_sylow
  obtain ⟨e, he⟩ := exists_smul_eq A T S
  have hmap : T.toSubgroup.map (MulAut.conj e).toMonoidHom = S.toSubgroup :=
    congrArg (fun U : Sylow p A => U.toSubgroup) he
  let χ := (MulAut.conj e).toMonoidHom.comp φ
  have hχ : χ.range ≤ S.toSubgroup := by
    rw [show χ.range = _ from MonoidHom.range_comp _ _, ← hmap]
    exact Subgroup.map_mono hT
  let ψ : P →* S := (Subgroup.inclusion hχ).comp χ.rangeRestrict
  have hψ : S.toSubgroup.subtype.comp ψ = χ := by
    ext x
    rfl
  exact ⟨ψ, e, hψ⟩

/-- A fixed Sylow subgroup of the automorphism group supplies semidirect
product representatives for complements of the same prime-power type. -/
theorem exists_action_in_sylow {N P : Type*} [Group N] [Finite N] [Group P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) (S : Sylow p (MulAut N))
    (φ : P →* MulAut N) :
    ∃ ψ : P →* S, Nonempty (N ⋊[φ] P ≃* N ⋊[S.toSubgroup.subtype.comp ψ] P) := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  obtain ⟨ψ, e, hψ⟩ := exists_conj_hom_into_sylow hP S φ
  have hcongr : (MulAut.conj e).toMonoidHom.comp (φ.comp (MulEquiv.refl P).symm.toMonoidHom) =
      (MulAut.conj e).toMonoidHom.comp φ := by
    ext x y
    rfl
  refine ⟨ψ, ⟨?_⟩⟩
  rw [hψ, ← hcongr]
  exact SemidirectProduct.congr' (φ₁ := φ) e (MulEquiv.refl P)

/-- The prime-two action cover. -/
theorem exists_action_in_sylow_two {N P : Type*} [Group N] [Finite N] [Group P]
    (hP : IsPGroup 2 P) (S : Sylow 2 (MulAut N)) (φ : P →* MulAut N) :
    ∃ ψ : P →* S, Nonempty (N ⋊[φ] P ≃* N ⋊[S.toSubgroup.subtype.comp ψ] P) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact exists_action_in_sylow hP S φ

/-- A family of action representatives bounds the classes for a fixed
kernel and complement. -/
theorem gWith_fixed_semidirect_le_of_representatives (N P : FiniteGrp.{0}) (n B : ℕ)
    {I : Type} [Finite I] (ψ : I → (P →* MulAut N)) (hI : Nat.card I ≤ B)
    (hψ : ∀ φ : P →* MulAut N, ∃ i, Nonempty (N ⋊[φ] P ≃* N ⋊[ψ i] P)) :
    gWith (fun G => ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) n ≤ B := by
  let (i : I) : Finite (N ⋊[ψ i] P) := Finite.of_equiv (N × P) SemidirectProduct.equivProd.symm
  let code (i : I) := cls (FiniteGrp.of (N ⋊[ψ i] P))
  have hcover : classesWith (fun G => ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) n ⊆
      Set.range code := by
    rintro c ⟨G, ⟨_, φ, ⟨e⟩⟩, hcls⟩
    obtain ⟨i, ⟨t⟩⟩ := hψ φ
    exact ⟨i, ((cls_eq_iff _ _).2 ⟨(e.trans t).symm⟩).trans hcls⟩
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := code))
    _ ≤ _ := hI

private theorem fixed_hall_action_classes_le (N P : FiniteGrp.{0}) (n a B : ℕ)
    {p : ℕ} [Fact p.Prime] (hP : Nat.card P = p ^ a)
    (S : Sylow p (MulAut N)) (hS : Nat.card S ≤ B) :
    gWith (fun G => ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) n ≤ B ^ a := by
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (P →* S) := Finite.of_injective (fun e : P →* S => (e : P → S)) DFunLike.coe_injective
  refine gWith_fixed_semidirect_le_of_representatives N P n (B ^ a)
    (fun ψ : P →* S => S.toSubgroup.subtype.comp ψ) ?_
    (exists_action_in_sylow (IsPGroup.of_card hP) S)
  have hB : 0 < B := (Nat.card_pos (α := S)).trans_le hS
  calc
    _ ≤ Nat.card S ^ Group.rank P := card_monoidHom_le_pow_rank
    _ ≤ B ^ Group.rank P := Nat.pow_le_pow_left hS _
    _ ≤ B ^ a := Nat.pow_le_pow_right hB (rank_le_of_card_prime_pow P (Fact.out : p.Prime) hP)

/-- A uniform bound on fixed kernel and complement classes can be summed over
restricted kernel and complement families. -/
theorem gWith_semidirect_classes_le (R T : FiniteGrp.{0} → Prop) (b c B : ℕ)
    (hB : ∀ N P : FiniteGrp.{0}, Nat.card N = b → R N → Nat.card P = c → T P →
      gWith (fun G => ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) (b * c) ≤ B) :
    gWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = b ∧ R N ∧
      ∃ P : FiniteGrp.{0}, Nat.card P = c ∧ T P ∧
        ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) (b * c) ≤
      gWith R b * (gWith T c * B) := by
  let Q (N P G : FiniteGrp.{0}) :=
    ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)
  let F (N G : FiniteGrp.{0}) := ∃ P : FiniteGrp.{0}, Nat.card P = c ∧ T P ∧ Q N P G
  apply gWith_by_restricted_kernel_le R F
  · rintro N N' G e ⟨P, hP, hT, φ, ⟨u⟩⟩
    exact ⟨P, hP, hT, _, ⟨u.trans (SemidirectProduct.congr' (φ₁ := φ) e.symm (MulEquiv.refl P))⟩⟩
  · intro N hN hR
    apply gWith_by_restricted_kernel_le T (Q N)
    · rintro P P' G e ⟨φ, ⟨u⟩⟩
      exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl N) e.symm)⟩⟩
    · intro P hP hT
      exact hB N P hN hR hP hT

/-- A bound on the fixed kernel and complement classes counts all the
normal Hall extensions with kernels in the given family. -/
theorem normal_hall_classes_le_of_action_class_bound (R : FiniteGrp.{0} → Prop)
    {b c B : ℕ} (hb : 0 < b) (hcop : b.Coprime c)
    (hB : ∀ N P : FiniteGrp.{0}, Nat.card N = b → R N → Nat.card P = c →
      gWith (fun G => ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) (b * c) ≤ B) :
    gWith (HasNormalSubgroupWith R b) (b * c) ≤ gWith R b * (g c * B) := by
  have hcover : gWith (HasNormalSubgroupWith R b) (b * c) ≤
      gWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = b ∧ R N ∧
        ∃ P : FiniteGrp.{0}, Nat.card P = c ∧ True ∧
          ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) (b * c) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, N, hNor, hR, hN⟩
    let : N.Normal := hNor
    have hindex : N.index = c := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      exact Nat.mul_left_cancel hb h
    have hcopN : Nat.Coprime (Nat.card N) N.index := by
      rwa [hN, hindex]
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcopN
    have hKcard : Nat.card K = c := hK.symm.index_eq_card.symm.trans hindex
    have hnormalizes : K ≤ Subgroup.normalizer (N : Set G) := N.normalizer_eq_top ▸ le_top
    let φ := N.normalizerMonoidHom.comp (Subgroup.inclusion hnormalizes)
    exact ⟨hG, FiniteGrp.of N, hN, hR, FiniteGrp.of K, hKcard, trivial, φ,
      ⟨(SemidirectProduct.mulEquivSubgroup hK).symm⟩⟩
  have h := gWith_semidirect_classes_le R (fun _ => True) b c B fun N P hN hR hP _ =>
    hB N P hN hR hP
  simpa [gWith, g] using hcover.trans h

/-- Bounds on Sylow subgroups of the kernel automorphism groups give a
class bound for normal Hall extensions with prime-power complements. -/
theorem normal_hall_classes_le_of_prime_power_complement (R : FiniteGrp.{0} → Prop)
    {b p B : ℕ} [Fact p.Prime] (a : ℕ) (hb : 0 < b) (hcop : b.Coprime p)
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = b → R N →
      ∀ S : Sylow p (MulAut N), Nat.card S ≤ B) :
    gWith (HasNormalSubgroupWith R b) (b * p ^ a) ≤ gWith R b * (g (p ^ a) * B ^ a) := by
  apply normal_hall_classes_le_of_action_class_bound R hb (hcop.pow_right a)
  intro N P hN hR hP
  let S : Sylow p (MulAut N) := Classical.choice inferInstance
  exact fixed_hall_action_classes_le N P (b * p ^ a) a B hP S (hB N hN hR S)

/-- A uniform bound on the Sylow two-subgroup orders of the automorphism
groups of the chosen kernels gives an upper bound for the normal Hall family. -/
theorem normal_hall_classes_le_of_sylow_order_bound (R : FiniteGrp.{0} → Prop)
    {b B : ℕ} (a : ℕ) (hb : Odd b)
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = b → R N →
      ∀ S : Sylow 2 (MulAut N), Nat.card S ≤ B) :
    gWith (HasNormalSubgroupWith R b) (b * 2 ^ a) ≤ gWith R b * (g (2 ^ a) * B ^ a) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbpos : 0 < b := by obtain ⟨k, hk⟩ := hb; omega
  exact normal_hall_classes_le_of_prime_power_complement R a hbpos
    (Nat.coprime_two_left.mpr hb).symm hB

/-- A uniform bound on the Sylow two-subgroup orders of automorphism groups
of odd abelian kernels gives an upper bound for the corresponding Hall family. -/
theorem normal_abelian_hall_classes_le_of_sylow_order_bound {b B : ℕ} (a : ℕ) (hb : Odd b)
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = b → IsAbelian N →
      ∀ S : Sylow 2 (MulAut N), Nat.card S ≤ B) :
    gWith (HasNormalAbelian b) (b * 2 ^ a) ≤ gWith IsAbelian b * (g (2 ^ a) * B ^ a) :=
  normal_hall_classes_le_of_sylow_order_bound IsAbelian a hb hB

/-- The group count splits by existence of a normal abelian subgroup of the given order. -/
theorem g_eq_normal_abelian_add_other (b n : ℕ) :
    g n = gWith (HasNormalAbelian b) n + gWith (fun G => ¬ HasNormalAbelian b G) n := by
  apply g_eq_gWith_add_gWith
  rintro G H ⟨e⟩ ⟨N, hNor, hAb, hN⟩
  let eN := e.subgroupMap N
  refine ⟨N.map e.toMonoidHom, hNor.map e.toMonoidHom e.surjective, ?_,
    (Nat.card_congr eN.symm.toEquiv).trans hN⟩
  change ∀ x y : N.map e.toMonoidHom, x * y = y * x
  intro x y
  exact eN.symm.injective ((eN.symm.map_mul x y).trans
    ((hAb (eN.symm x) (eN.symm y)).trans (eN.symm.map_mul y x).symm))

end Erdos1160

/-- info: 'Erdos1160.normal_abelian_hall_classes_le_of_sylow_order_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_abelian_hall_classes_le_of_sylow_order_bound

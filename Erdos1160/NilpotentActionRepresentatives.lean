module

public import Erdos1160.NormalAbelianHallCount
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Erdos1160

private def HasConjugateHomRepresentatives (P A : Type) [Group P] [Group A] (B : ℕ) : Prop :=
  ∃ I : Type, ∃ _ : Finite I, ∃ ψ : I → (P →* A), Nat.card I ≤ B ∧
    ∀ φ : P →* A, ∃ i : I, ∃ u : A, (MulAut.conj u).toMonoidHom.comp φ = ψ i

private theorem HasConjugateHomRepresentatives.congr_domain {P Q A : Type}
    [Group P] [Group Q] [Group A] {B : ℕ} (h : HasConjugateHomRepresentatives P A B)
    (e : Q ≃* P) : HasConjugateHomRepresentatives Q A B := by
  obtain ⟨I, hI, ψ, hcard, hψ⟩ := h
  refine ⟨I, hI, fun i => (ψ i).comp e.toMonoidHom, hcard, fun φ => ?_⟩
  obtain ⟨i, u, hu⟩ := hψ (φ.comp e.symm.toMonoidHom)
  refine ⟨i, u, ?_⟩
  ext x
  have hx := DFunLike.congr_fun hu (e x)
  simpa using hx

private theorem HasConjugateHomRepresentatives.prod {P Q A : Type}
    [Group P] [Group Q] [Group A] {B C : ℕ}
    (hP : HasConjugateHomRepresentatives P A B)
    (hQ : ∀ φ : P →* A, HasConjugateHomRepresentatives Q (Subgroup.centralizer (φ.range : Set A)) C) :
    HasConjugateHomRepresentatives (P × Q) A (B * C) := by
  obtain ⟨I, hI, f, hIf, hf⟩ := hP
  let D i := Subgroup.centralizer ((f i).range : Set A)
  have hcover (i : I) := hQ (f i)
  choose J hJ g hJg hg using hcover
  let : Fintype I := Fintype.ofFinite I
  let (i : I) := hJ i
  let v (i : I) (j : J i) : Q →* A := (D i).subtype.comp (g i j)
  have hcomm (i : I) (j : J i) (x : P) (y : Q) : Commute (f i x) (v i j y) :=
    Subgroup.mem_centralizer_iff.mp (g i j y).property _ ⟨x, rfl⟩
  let rep (x : Σ i, J i) := (f x.1).noncommCoprod (v x.1 x.2) (hcomm x.1 x.2)
  refine ⟨Σ i, J i, inferInstance, rep, ?_, ?_⟩
  · calc
      _ = ∑ i : I, Nat.card (J i) := Nat.card_sigma
      _ ≤ ∑ _ : I, C := Finset.sum_le_sum fun i _ => hJg i
      _ = Nat.card I * C := by simp [Nat.card_eq_fintype_card]
      _ ≤ B * C := Nat.mul_le_mul_right _ hIf
  · intro φ
    obtain ⟨i, u, hu⟩ := hf (φ.comp (MonoidHom.inl P Q))
    let φ' := (MulAut.conj u).toMonoidHom.comp φ
    have hf' : φ'.comp (MonoidHom.inl P Q) = f i := by simpa [φ', MonoidHom.comp_assoc] using hu
    let toD : Q →* D i := (φ'.comp (MonoidHom.inr P Q)).codRestrict (D i) fun y => by
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨x, rfl⟩
      rw [← hf']
      exact (MonoidHom.commute_inl_inr x y).map φ'
    obtain ⟨j, z, hz⟩ := hg i toD
    refine ⟨⟨i, j⟩, (z : A) * u, ?_⟩
    ext w
    rcases w with ⟨x, y⟩
    have hx : φ' (x, 1) = f i x := DFunLike.congr_fun hf' x
    have hy : (z : A) * φ' (1, y) * (z : A)⁻¹ = v i j y := by
      have h := congrArg Subtype.val (DFunLike.congr_fun hz y)
      exact h
    have hfix : MulAut.conj (z : A) (f i x) = f i x := by
      have h := Subgroup.mem_centralizer_iff.mp z.property _ ⟨x, rfl⟩
      rw [MulAut.conj_apply, ← h, mul_assoc, mul_inv_cancel, mul_one]
    calc
      _ = MulAut.conj (z : A) (φ' (x, y)) := by
        simp [φ', MulAut.conj_apply, mul_assoc]
      _ = MulAut.conj (z : A) (φ' (x, 1) * φ' (1, y)) := by
        rw [← map_mul]
        simp
      _ = _ := by
        rw [map_mul, hx, hfix]
        exact congrArg (f i x * ·) hy

private theorem HasConjugateHomRepresentatives.of_card_prime_pow {P A : Type}
    [Group P] [Finite P] [Group A] [Finite A] {p a B : ℕ} [Fact p.Prime]
    (hP : Nat.card P = p ^ a) (S : Sylow p A) (hS : Nat.card S ≤ B) :
    HasConjugateHomRepresentatives P A (B ^ a) := by
  let : Finite (P →* S) :=
    Finite.of_injective (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  refine ⟨P →* S, inferInstance, fun ψ => S.toSubgroup.subtype.comp ψ, ?_, fun φ => ?_⟩
  · exact (card_monoidHom_le_pow_rank.trans (Nat.pow_le_pow_left hS _)).trans
      (Nat.pow_le_pow_right (Nat.card_pos.trans_le hS)
        (rank_le_of_card_prime_pow P (Fact.out : p.Prime) hP))
  · obtain ⟨ψ, u, hu⟩ := exists_conj_hom_into_sylow (IsPGroup.of_card hP) S φ
    exact ⟨ψ, u, hu.symm⟩

/-- A finite nilpotent group of odd order has a bounded family of homomorphisms
up to conjugation, when odd prime-power subgroups of the target have bounded order. -/
theorem exists_nilpotent_odd_hom_representatives
    (P A : Type) [Group P] [Finite P] [Group.IsNilpotent P] [Group A] [Finite A]
    (hodd : Odd (Nat.card P)) (B : ℕ)
    (hB : ∀ (p : ℕ) (S : Subgroup A), p.Prime → p ≠ 2 → IsPGroup p S → Nat.card S ≤ B) :
    ∃ I : Type, ∃ _ : Finite I, ∃ ψ : I → (P →* A),
      Nat.card I ≤ B ^ (Nat.card P).primeFactorsList.length ∧
        ∀ φ : P →* A, ∃ i : I, ∃ u : A, (MulAut.conj u).toMonoidHom.comp φ = ψ i := by
  change HasConjugateHomRepresentatives P A (B ^ (Nat.card P).primeFactorsList.length)
  induction hn : Nat.card P using Nat.strong_induction_on generalizing P A with
  | h n ih =>
    by_cases h1 : n = 1
    · have hP : Nat.card P = 1 := hn.trans h1
      let : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp hP.le
      refine ⟨PUnit, inferInstance, fun _ => 1, by simp [h1], fun φ => ⟨PUnit.unit, 1, ?_⟩⟩
      ext x
      rw [Subsingleton.elim x 1]
      simp
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
      have hp2 : p ≠ 2 := fun eq => hodd.not_two_dvd_nat (hn.symm ▸ eq ▸ hpdvd)
      let : Fact p.Prime := ⟨hp⟩
      let R : Sylow p P := default
      let H := (R : Subgroup P)
      let : H.Normal := inferInstance
      obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime R.card_coprime_index
      have hcardK : H.index = Nat.card K := hK.symm.index_eq_card
      have hcop : (Nat.card H).Coprime (Nat.card K) := hcardK ▸ R.card_coprime_index
      have hcomm (x : H) (y : K) : Commute (x : P) (y : P) :=
        Group.IsNilpotent.commute_of_orderOf_coprime
          (hcop.of_dvd (H.orderOf_dvd_natCard x.property) (K.orderOf_dvd_natCard y.property))
      let e := MulEquiv.ofBijective (H.subtype.noncommCoprod K.subtype hcomm) hK
      have hR : Nat.card H = p ^ (Nat.card P).factorization p := R.card_eq_multiplicity
      have hHlarge : 1 < Nat.card H := (Subgroup.one_lt_card_iff_ne_bot H).2
        (R.ne_bot_of_dvd_card (hn.symm ▸ hpdvd))
      have hKlt : Nat.card K < n := by
        have hlt := Nat.mul_lt_mul_of_pos_right hHlarge (Nat.card_pos (α := K))
        have hprod : Nat.card H * Nat.card K = n := hK.card_mul_card.trans hn
        simpa only [one_mul, hprod] using hlt
      have hKodd : Odd (Nat.card K) := hodd.of_dvd_nat K.card_subgroup_dvd_card
      let S : Sylow p A := default
      have hHcover := HasConjugateHomRepresentatives.of_card_prime_pow hR S
        (hB p S hp hp2 S.isPGroup')
      have hKcover (f : H →* A) :
          HasConjugateHomRepresentatives K (Subgroup.centralizer (f.range : Set A))
            (B ^ (Nat.card K).primeFactorsList.length) := by
        let T := Subgroup.centralizer (f.range : Set A)
        apply ih (Nat.card K) hKlt K T hKodd
        · intro q S hq hq2 hS
          have h := hB q (S.map T.subtype) hq hq2 (hS.map T.subtype)
          rwa [Subgroup.card_map_of_injective T.subtype_injective] at h
        · rfl
      have hsum := (Nat.perm_primeFactorsList_mul
        (Nat.card_pos (α := H)).ne' (Nat.card_pos (α := K)).ne').length_eq
      rw [hK.card_mul_card, List.length_append, hR, hp.primeFactorsList_pow,
        List.length_replicate] at hsum
      rw [← hn, hsum, pow_add]
      exact (hHcover.prod hKcover).congr_domain e.symm

end Erdos1160

/-- info: 'Erdos1160.exists_nilpotent_odd_hom_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_nilpotent_odd_hom_representatives

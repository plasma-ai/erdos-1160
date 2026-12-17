module

public import Erdos1160.NormalPrime
public import Erdos1160.SplitActionCount

import all Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderFourAndSix
import Erdos1160.PrimeTimesSmaller
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Transfer

/-!
# Prime-order Sylow subgroups with full-index counts

If the Sylow count equals the index, the subgroup is self-normalizing.
Transfer then gives a normal complement. The two possibilities are
counted by the normal-prime estimate and the split action estimate.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem cyclic_prime_rank_le_one (p : ℕ) [NeZero p] :
    Group.rank (CyclicPrime p) ≤ 1 := by
  let C := CyclicPrime p
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic C)
  classical
  have hx' : Subgroup.closure (↑({x} : Finset C) : Set C) = ⊤ := by
    simpa only [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure] using hx
  exact (Group.rank_le hx').trans_eq (Finset.card_singleton x)

private theorem rank_le_prime_factor_length (N : Type*) [Group N] [Finite N] :
    Group.rank N ≤ (Nat.card N).primeFactorsList.length := by
  obtain ⟨s, hs, hcard⟩ := extend_generators (∅ : Finset N)
  simpa using (Group.rank_le hs).trans hcard

private theorem prime_sylow_normal_or_full_index_split
    {p m : ℕ} [NeZero p] (hp : p.Prime) (hcop : p.Coprime m)
    (hcount : ∀ d : ℕ, d ∣ m → d ≡ 1 [MOD p] → d = 1 ∨ d = m)
    (G : FiniteGrp.{0}) (hG : Nat.card G = p * m) :
    HasNormalPrime p G ∨ ∃ N : FiniteGrp.{0}, Nat.card N = m ∧
      HasSplitPresentation N (FiniteGrp.of (CyclicPrime p)) G := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have ⟨hP, hindex⟩ : Nat.card P = p ∧ P.index = m := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (by simpa only [pow_one] using hG) (hp.coprime_iff_not_dvd.mp hcop)
  rcases hcount _ (hindex ▸ P.card_dvd_index) (card_sylow_modEq_one p G) with hs | hs
  · let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hs.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, hP⟩
  · let H := Subgroup.normalizer (P : Set G)
    have hHidx : H.index = m := P.card_eq_index_normalizer.symm.trans hs
    have hH := H.card_mul_index
    rw [hHidx, hG] at hH
    have hm : 0 < m := hs ▸ Nat.card_pos (α := Sylow p G)
    have hHcard : Nat.card H = p := Nat.eq_of_mul_eq_mul_right hm hH
    have hEq : (P : Subgroup G) = H := Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer
      (hHcard.trans hP.symm).le
    let : IsCyclic P := isCyclic_of_prime_card hP
    have hcentral : H ≤ Subgroup.centralizer (P : Set G) := by
      rw [← hEq]
      exact Subgroup.le_centralizer (H := (P : Subgroup G))
    let N := (MonoidHom.transferSylow P hcentral).ker
    have hN : N.IsComplement' (P : Subgroup G) :=
      MonoidHom.ker_transferSylow_isComplement' P hcentral
    have hC : Nat.card (CyclicPrime p) = p := by simp [CyclicPrime]
    let eP : P ≃* CyclicPrime p := mulEquivOfPrimeCardEq hP hC
    let e := (SemidirectProduct.mulEquivSubgroup hN).symm.trans
      (SemidirectProduct.congr' (MulEquiv.refl N) eP)
    exact Or.inr ⟨FiniteGrp.of N, hN.index_eq_card.symm.trans hindex, _, ⟨e⟩⟩

/-- Bound the classes when the only possible Sylow counts are one and the index. -/
theorem g_prime_mul_le_of_full_index_sylow_count {p m : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hcop : p.Coprime m)
    (hcount : ∀ d : ℕ, d ∣ m → d ≡ 1 [MOD p] → d = 1 ∨ d = m) :
    g (p * m) ≤ (m + m ^ m.primeFactorsList.length) * g m := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let C := FiniteGrp.of (CyclicPrime p)
  let A := classesWith (HasNormalPrime p) (p * m)
  let B := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = m ∧
    HasSplitPresentation N C E) (p * m)
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = p * m} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases prime_sylow_normal_or_full_index_split hp hcop hcount G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ m * g m := normal_prime_classes_le p m hcop
  have hB : B.ncard ≤ g m * m ^ m.primeFactorsList.length := by
    apply gWith_split_le_of_fixed_complement_bound
    intro N hN
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let : Finite (C →* MulAut N) := Finite.of_injective
      (fun f : C →* MulAut N => (f : C → MulAut N)) DFunLike.coe_injective
    apply gWith_split_le_of_representatives N C (p * m) _
    refine ⟨C →* MulAut N, inferInstance, id, ?_, fun φ => ⟨φ, ⟨MulEquiv.refl _⟩⟩⟩
    have hR := rank_le_prime_factor_length N
    rw [hN] at hR
    have hAut := card_mulAut_le_card_pow_rank N
    rw [hN] at hAut
    calc
      _ ≤ Nat.card (MulAut N) ^ Group.rank C := card_monoidHom_le_card_pow_rank
      _ ≤ Nat.card (MulAut N) ^ 1 :=
        Nat.pow_le_pow_right Nat.card_pos (cyclic_prime_rank_le_one p)
      _ ≤ m ^ m.primeFactorsList.length :=
        (by simpa only [pow_one] using hAut : _ ≤ m ^ Group.rank N).trans
          (Nat.pow_le_pow_right hm hR)
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ m * g m + g m * m ^ m.primeFactorsList.length := Nat.add_le_add hA hB
    _ = _ := by rw [Nat.mul_comm (g m), Nat.add_mul]

private theorem full_index_count_of_finite {p m : ℕ} (hm : 0 < m)
    (h : ∀ d : Fin (m + 1), (d : ℕ) ∣ m → (d : ℕ) ≡ 1 [MOD p] →
      (d : ℕ) = 1 ∨ (d : ℕ) = m) :
    ∀ d : ℕ, d ∣ m → d ≡ 1 [MOD p] → d = 1 ∨ d = m := by
  intro d hd he
  exact h ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd he

/-- There are at most 64160 isomorphism classes of groups of order 380. -/
theorem g_three_hundred_eighty_le : g 380 ≤ 64160 := by
  have h := g_prime_mul_le_of_full_index_sylow_count
    (p := 19) (m := 20) (by decide) (by decide) (by decide)
    (full_index_count_of_finite (by decide) (by decide +kernel))
  have h20 := g_prime_mul_le_of_lt (m := 4) Nat.prime_five (by decide) (by decide)
  rw [g_four] at h20
  exact h.trans ((Nat.mul_le_mul_left _ h20).trans (by decide +kernel))

/-- info: 'Erdos1160.g_prime_mul_le_of_full_index_sylow_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_prime_mul_le_of_full_index_sylow_count

end Erdos1160

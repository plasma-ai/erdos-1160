module

public import Erdos1160.Classes
public import Erdos1160.Order2520BranchArithmetic
public import Erdos1160.Order840FifteenNormalizer
import all Erdos1160.Order1344RegularInvolutionCount

/-!
# Counting the marked normalizer element and its involution movers
-/

@[expose] public section

open Equiv Subgroup Finset

namespace Erdos1160.Order2520

abbrev Invol (n : ℕ) := {t : Perm (Fin n) // t^2 = 1}

def moverGroup {n k : ℕ} (v : Perm (Fin n))
    (a : normalizer (zpowers v : Set (Perm (Fin n)))) (t : Fin k → Invol n) : Subgroup (Perm (Fin n)) :=
  (zpowers v ⊔ zpowers a.val) ⊔ ⨆ j, zpowers (t j).val

/-- The bound charges the entire ambient normalizer and the requested number of involutions. -/
theorem gWith_seven_mover_cover {n k : ℕ} (v : Perm (Fin n)) (P : FiniteGrp.{0} → Prop)
    (hcov : ∀ G : FiniteGrp.{0}, Nat.card G = 2520 → P G →
      ∃ (a : normalizer (zpowers v : Set (Perm (Fin n)))) (t : Fin k → Invol n),
        Nonempty (G ≃* ↥(moverGroup v a t))) :
    gWith P 2520 ≤ Nat.card (normalizer (zpowers v : Set (Perm (Fin n)))) * (Nat.card (Invol n))^k := by
  classical
  let T := normalizer (zpowers v : Set (Perm (Fin n))) × (Fin k → Invol n)
  let f (x : T) := cls (FiniteGrp.of ↥(moverGroup v x.1 x.2))
  have h : classesWith P 2520 ⊆ Set.range f := by
    rintro _ ⟨G, ⟨hG,hP⟩,rfl⟩
    obtain ⟨a,t,he⟩ := hcov G hG hP
    exact ⟨⟨a,t⟩,((cls_eq_iff G _).2 he).symm⟩
  have hC : Nat.card T = Nat.card (normalizer (zpowers v : Set (Perm (Fin n)))) * (Nat.card (Invol n)) ^ k := by
    rw [Nat.card_prod,Nat.card_fun,Nat.card_fin]
  exact (Set.ncard_le_ncard h (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans_eq hC)

def shift15 : Perm (Fin 15) :=
  (swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6) *
  (swap 7 8 * swap 8 9 * swap 9 10 * swap 10 11 * swap 11 12 * swap 12 13)

def shift21 : Perm (Fin 21) :=
  ((swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6) *
   (swap 7 8 * swap 8 9 * swap 9 10 * swap 10 11 * swap 11 12 * swap 12 13)) *
   (swap 14 15 * swap 15 16 * swap 16 17 * swap 17 18 * swap 18 19 * swap 19 20)

private theorem shift15_pow : shift15^7 = 1 := by apply Perm.ext; decide +kernel
private theorem shift21_pow : shift21^7 = 1 := by apply Perm.ext; decide +kernel
private theorem shift15_support : shift15.support.card = 14 := by decide +kernel
private theorem shift21_support : shift21.support.card = 21 := by decide +kernel

theorem conjugate_shift_of_support {n k : ℕ} (u v : Perm (Fin n)) (hu : u^7 = 1) (hv : v^7 = 1)
    (hSu : u.support.card = k) (hSv : v.support.card = k) : IsConj u v := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hc (p : Perm (Fin n)) (h : p^7 = 1) (hs : p.support.card = k) :
      p.cycleType = Multiset.replicate (k / 7) 7 := by
    have ht := Perm.cycleType_of_pow_prime_eq_one h
    have hh := p.sum_cycleType
    rw [ht,Multiset.sum_replicate,nsmul_eq_mul,hs] at hh
    change p.cycleType.card * 7 = k at hh
    have he : p.cycleType.card = k/7 := by omega
    simpa only [he] using ht
  exact Perm.isConj_iff_cycleType_eq.mpr ((hc u hu hSu).trans (hc v hv hSv).symm)

theorem conjugate_shift15 (u : Perm (Fin 15)) (hu : u^7 = 1) (hSu : u.support.card = 14) :
    IsConj u shift15 := conjugate_shift_of_support u shift15 hu shift15_pow hSu shift15_support

theorem conjugate_shift21 (u : Perm (Fin 21)) (hu : u^7 = 1) (hSu : u.support.card = 21) :
    IsConj u shift21 := conjugate_shift_of_support u shift21 hu shift21_pow hSu shift21_support

theorem shift15_normalizer_bound : Nat.card (normalizer (zpowers shift15 : Set (Perm (Fin 15)))) ≤ 588 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hne : shift15 ≠ 1 := fun h => by have := shift15_support; simp [h] at this
  exact Nat.le_of_dvd (by decide) (card_normalizer_two_seven_cycles_dvd (Fintype.card_fin 15)
    _ shift15 rfl (orderOf_eq_prime shift15_pow hne) shift15_support)

theorem shift21_normalizer_bound : Nat.card (normalizer (zpowers shift21 : Set (Perm (Fin 21)))) ≤ 12348 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let C := zpowers shift21
  let f := C.normalizerMonoidHom
  have hne : shift21 ≠ 1 := fun h => by have := shift21_support; simp [h] at this
  have hC : Nat.card C = 7 := (Nat.card_zpowers _).trans (orderOf_eq_prime shift21_pow hne)
  let : IsCyclic C := isCyclic_of_prime_card hC
  have ht := Perm.cycleType_of_pow_prime_eq_one shift21_pow
  have hsum := shift21.sum_cycleType
  rw [ht,Multiset.sum_replicate,nsmul_eq_mul,shift21_support] at hsum
  have hct : shift21.cycleType = Multiset.replicate 3 7 := by
    change shift21.cycleType.card * 7 = 21 at hsum
    have h : shift21.cycleType.card = 3 := by omega
    simpa only [h] using ht
  have hz : Nat.card (centralizer ({shift21} : Set (Perm (Fin 21)))) = 2058 := by
    rw [Perm.nat_card_centralizer,Fintype.card_fin,hct]
    norm_num [Multiset.replicate_succ,Nat.factorial]
  have hk : Nat.card f.ker = 2058 := by
    change Nat.card C.normalizerMonoidHom.ker = 2058
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (subgroupOfEquivOfLe (centralizer_le_normalizer (C : Set (Perm (Fin 21))))).toEquiv]
    change Nat.card (centralizer (zpowers shift21 : Set (Perm (Fin 21)))) = _
    rw [zpowers_eq_closure,centralizer_closure,hz]
  have hA : Nat.card (MulAut C) = 6 := by rw [IsCyclic.card_mulAut,hC]; decide
  have hr := f.range.card_le_card_group.trans_eq hA
  have h := card_ker_mul_card_range f
  change Nat.card f.ker * Nat.card f.range = Nat.card (normalizer (C : Set (Perm (Fin 21)))) at h
  rw [hk] at h
  change Nat.card (normalizer (C : Set (Perm (Fin 21)))) ≤ 12348
  omega

theorem invol21_bound : Nat.card (Invol 21) ≤ 119952692896 := card_order1344_involution_le

end Erdos1160.Order2520

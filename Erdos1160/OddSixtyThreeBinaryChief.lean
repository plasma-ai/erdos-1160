module

public import Erdos1160.SylowPermutationChiefRecurrence
public import Erdos1160.OddCoreFaithfulConjugation
public import Erdos1160.CoprimeSylowAutomorphismProduct
public import Erdos1160.SylowCore
public import Erdos1160.SolvableChiefFactor
import all Erdos1160.SylowPermutationChiefRecurrence
import all Erdos1160.OddExtensionFibers

@[expose] public section
open Finset
namespace Erdos1160.SeedFifteen

/-- A solvable group of odd part 63 with Sylow two-subgroup of order at least 64 has nontrivial binary core. -/
theorem normalCore_ne_bot_of_odd_sixty_three {E : Type} [Group E] [Finite E] [Group.IsSolvable E]
    {a : ℕ} (hE : Nat.card E = 2^a*63) (ha : 6 ≤ a) (P : Sylow 2 E) : P.normalCore ≠ ⊥ := by
  intro hbot
  have hnormal (D : Subgroup E) (hD : D.Normal) (hp : IsPGroup 2 D) : D = ⊥ := by
    let : D.Normal := hD
    have hle : D ≤ P.normalCore := Subgroup.normal_le_normalCore.mpr (hp.le_sylow_of_normal P)
    exact le_bot_iff.mp (hbot ▸ hle)
  obtain ⟨H,hH,hodd,hfaith⟩ := exists_normal_odd_subgroup_faithful_binary_conjugation hnormal
  let : H.Normal := hH
  let : Finite (MulAut H) := Finite.of_injective (fun e : MulAut H => (e : H → H)) DFunLike.coe_injective
  have hd : Nat.card H ∣ 63 := ((Nat.coprime_two_right.mpr hodd).pow_right a).dvd_of_dvd_mul_left
    (hE ▸ H.card_subgroup_dvd_card)
  let f := (MulAut.conjNormal (H := H)).comp P.toSubgroup.subtype
  have hi : Function.Injective f := hfaith P P.isPGroup'
  obtain ⟨S,hS⟩ := (P.isPGroup'.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
  have hnum : ∀ d ∈ Nat.divisors 63, (∏ q ∈ d.primeFactors, sylowLinearBound 2 q (d.factorization q)) ≤ 32 := by
    decide +kernel
  have h64 : 64 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have h32 : 2^a ≤ 32 := calc
    _ = Nat.card P := (sylow_card_index_of_card_eq_prime_pow_mul P hE (by decide)).1.symm
    _ = Nat.card f.range := Nat.card_congr (MonoidHom.ofInjective hi).toEquiv
    _ ≤ Nat.card S := Subgroup.card_le_of_le hS
    _ ≤ _ := card_sylow_mulAut_le_prod_linear_of_not_dvd_card hodd.not_two_dvd_nat S
    _ ≤ 32 := hnum _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
  omega

/-- In this range a closed chief-factor table only needs its binary rows. -/
theorem solvable_le_binary_chief_of_odd_sixty_three {a n z : ℕ} (ha : 6 ≤ a) (hn : n = 2^a*63)
    (cap : Fin a → ℕ) (hc : ∀ i : Fin a, gWith (fun Q => Group.IsSolvable Q) (n/2^(i.val+1)) ≤ cap i)
    (hz : (∑ i : Fin a, cap i * sylowChiefWeight n (2^(i.val+1))) ≤ z) :
    gWith (fun E => Group.IsSolvable E) n ≤ z := by
  classical
  let A : FiniteGrp.{0} → Prop := fun Q => Group.IsSolvable Q
  let B (i : Fin a) := HasElementaryChiefFactorWithQuotient A 2 (i.val+1) (n/2^(i.val+1))
  have hcover : gWith A n ≤ ∑ i : Fin a, gWith (B i) n := by
    apply gWith_le_sum_of_cover
    intro E hE hsol
    let : Group.IsSolvable E := hsol
    let P : Sylow 2 E := default
    obtain ⟨N,p,r,hN,hle,_,hmin,hp,hr,hcard,he⟩ :=
      exists_minimal_normal_elementary_abelian P.normalCore
        (normalCore_ne_bot_of_odd_sixty_three (hE.trans hn) ha P)
    let : N.Normal := hN
    have hd : p^r ∣ 2^a := by
      rw [← hcard, ← (sylow_card_index_of_card_eq_prime_pow_mul P (hE.trans hn) (by decide)).1]
      exact Subgroup.card_dvd_of_le (hle.trans P.normalCore_le)
    have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow ((dvd_pow_self p hr.ne').trans hd))
    subst p
    have hrle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by positivity) hd)
    let i : Fin a := ⟨r-1,by omega⟩
    have hi : i.val+1 = r := by dsimp [i]; omega
    refine ⟨i, ?_⟩
    change HasElementaryChiefFactorWithQuotient A 2 (i.val+1) (n/2^(i.val+1)) E
    rw [hi]
    refine ⟨N,hN,?_,inferInstanceAs (Group.IsSolvable (E ⧸ N)),he,hmin⟩
    rw [← hcard, ← hE, ← N.index_eq_card, Subgroup.index_eq_card_div]
  apply hcover.trans ((sum_le_sum fun i _ => ?_).trans hz)
  let d := 2^(i.val+1)
  let q := n/d
  have hdiv : d ∣ n := by
    rw [hn]
    exact (Nat.pow_dvd_pow 2 (by have := i.isLt; omega : i.val+1 ≤ a)).trans (dvd_mul_right _ _)
  have hzero := gWith_elementary_chief_factor_with_quotient_le_of_bound A 2 (i.val+1) q
    (sylowChiefCost d q) (by omega) (sylowChiefCost_bound 2 (i.val+1) q (by omega))
  change gWith (HasElementaryChiefFactorWithQuotient A 2 (i.val+1) q) n ≤ _
  have heq : 2^(i.val+1)*q = n := Nat.mul_div_cancel' hdiv
  rw [heq] at hzero
  apply hzero.trans (Nat.mul_le_mul (hc i) ?_)
  by_cases he : SeedFourteen.binaryChiefExcluded d q
  · simp [sylowChiefCost,he]
  · have hm : d.minFac.Prime := by rw [Nat.prime_two.pow_minFac (Nat.succ_ne_zero i.val)]; exact Nat.prime_two
    simp only [sylowChiefCost, ite_eq_right he, sylowChiefWeight]
    rw [Nat.factorization_def q hm]

end Erdos1160.SeedFifteen

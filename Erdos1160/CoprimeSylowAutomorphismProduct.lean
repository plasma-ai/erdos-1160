module

public import Erdos1160.SylowActionCount
public import Erdos1160.FrattiniCoprimeSylow
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Coprime Sylow automorphisms

A coprime prime-power group of automorphisms fixes some Sylow subgroup
for each prime dividing the group order. Those Sylow subgroups generate
the group, so restriction gives an injective product of Sylow actions.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Erdos1160

/-- Bound coprime Sylow automorphisms by their restrictions to the
Sylow subgroups of the original group. -/
theorem card_sylow_mulAut_le_prod_of_not_dvd_card
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : ¬ p ∣ Nat.card G) (S : Sylow p (MulAut G)) (B : ℕ → ℕ)
    (hB : ∀ q ∈ (Nat.card G).primeFactors, ∀ (Q : Sylow q G)
      (T : Sylow p (MulAut Q)), Nat.card T ≤ B q) :
    Nat.card S ≤ ∏ q ∈ (Nat.card G).primeFactors, B q := by
  classical
  let I := (Nat.card G).primeFactors
  let : MulDistribMulAction S G :=
    MulDistribMulAction.compHom G (S : Subgroup (MulAut G)).subtype
  have hfixed (q : I) : ∃ Q : Sylow q G, Q ∈ MulAction.fixedPoints S (Sylow q G) := by
    let : Fact (Nat.Prime (q : ℕ)) := ⟨Nat.prime_of_mem_primeFactors q.property⟩
    let R : Sylow q G := default
    have hcard : Nat.card (Sylow q G) ∣ Nat.card G := R.card_dvd_index.trans R.index_dvd_card
    exact S.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card _ fun h => hG (h.trans hcard)
  choose Q hQ using hfixed
  have hstable (q : I) (s : S) {x : G} (hx : x ∈ (Q q : Subgroup G)) :
      (s : MulAut G) x ∈ (Q q : Subgroup G) := by
    change s • x ∈ (Q q : Subgroup G)
    have he := congrArg (fun R : Sylow q G => (R : Subgroup G))
      (MulAction.mem_fixedPoints.mp (hQ q) s)
    change (s • (Q q : Subgroup G)) = (Q q : Subgroup G) at he
    rw [← he]
    exact Subgroup.smul_mem_pointwise_smul x s (Q q) hx
  let restrict (q : I) : S →* MulAut (Q q) :=
    { toFun := fun s =>
        { toFun := fun x => ⟨(s : MulAut G) x, hstable q s x.property⟩
          invFun := fun x => ⟨(↑(s⁻¹) : MulAut G) x, hstable q s⁻¹ x.property⟩
          left_inv := fun x => Subtype.ext ((s : MulAut G).symm_apply_apply (x : G))
          right_inv := fun x => Subtype.ext ((s : MulAut G).apply_symm_apply (x : G))
          map_mul' := fun x y => Subtype.ext (map_mul (s : MulAut G) (x : G) (y : G)) }
      map_one' := by ext x; rfl
      map_mul' := by intro a b; ext x; rfl }
  have htarget (q : I) : ∃ T : Sylow p (MulAut (Q q)), (restrict q).range ≤ T := by
    exact (S.isPGroup'.of_surjective (restrict q).rangeRestrict
      (restrict q).rangeRestrict_surjective).exists_le_sylow
  choose T hT using htarget
  let f (s : S) (q : I) : T q := ⟨restrict q s, hT q ⟨s, rfl⟩⟩
  have hf : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense (Subgroup.closure_univ (G := G))
    intro x _
    have hle : (⨆ q, (Q q : Subgroup G)) ≤
        ((s : MulAut G).toMonoidHom).eqLocus ((t : MulAut G).toMonoidHom) := by
      refine iSup_le fun q y hy => ?_
      exact congrArg (fun z : T q => ((z : MulAut (Q q)) ⟨y, hy⟩ : G)) (congrFun he q)
    exact hle (iSup_sylow_family_eq_top Q ▸ Subgroup.mem_top x)
  let (q : I) : Finite (MulAut (Q q)) :=
    Finite.of_injective (fun a : MulAut (Q q) => (a : Q q → Q q)) DFunLike.coe_injective
  calc
    _ ≤ Nat.card (∀ q : I, T q) := Nat.card_le_card_of_injective f hf
    _ = ∏ q : I, Nat.card (T q) := Nat.card_pi
    _ ≤ ∏ q : I, B q := Finset.prod_le_prod fun q _ => hB q q.property (Q q) (T q)
    _ = _ := Finset.prod_coe_sort _ B

/-- The largest coprime Sylow order in linear groups of dimensions through
the prime-power exponent bounds each automorphism factor. -/
def sylowLinearBound (p q a : ℕ) : ℕ :=
  (Finset.range (a + 1)).sup fun d =>
    p ^ (((Finset.range d).prod fun i => q ^ d - q ^ i).factorization p)

/-- Bound a coprime Sylow of the automorphism group using only the prime
factorization of the group order. -/
theorem card_sylow_mulAut_le_prod_linear_of_not_dvd_card
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : ¬ p ∣ Nat.card G) (S : Sylow p (MulAut G)) :
    Nat.card S ≤ ∏ q ∈ (Nat.card G).primeFactors, sylowLinearBound p q ((Nat.card G).factorization q) := by
  apply card_sylow_mulAut_le_prod_of_not_dvd_card hG S
  intro q hq Q T
  let : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  have hpq : q ≠ p := fun he => hG (he ▸ Nat.dvd_of_mem_primeFactors hq)
  apply card_sylow_mulAut_le_of_prime_power hpq Q.card_eq_multiplicity T
  intro d hd
  rw [Matrix.card_GL_field (𝔽 := ZMod q), ZMod.card]
  have hprod : (∏ i : Fin d, (q ^ d - q ^ (i : ℕ))) =
      ∏ i ∈ Finset.range d, (q ^ d - q ^ i) :=
    Fin.prod_univ_eq_prod_range (fun i => q ^ d - q ^ i) d
  rw [hprod]
  unfold sylowLinearBound
  exact Finset.le_sup
    (f := fun d => p ^ (((Finset.range d).prod fun i => q ^ d - q ^ i).factorization p))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))

/-- info: 'Erdos1160.card_sylow_mulAut_le_prod_linear_of_not_dvd_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_sylow_mulAut_le_prod_linear_of_not_dvd_card

end Erdos1160

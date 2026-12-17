module

public import Erdos1160.TwoGeneratorSylowDefectCount
public import Erdos1160.InductiveSplitKernelWindow
import all Erdos1160.InductiveSplitKernelWindow
import all Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Counting binary kernels with small center in arbitrary extensions -/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- The kernel and quotient orders and a bound on the kernel center. -/
def HasSmallCenterKernelOrders (r c v : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2^r ∧ Nat.card (center N) ≤ 2^c ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = v ∧ Nonempty (GroupExtension N E Q)

private theorem gWith_fixed_small_center_kernel_le (N Q : FiniteGrp.{0}) {r c z : ℕ}
    (hN : Nat.card N = 2^r) (hc : Nat.card (center N) ≤ 2^c) (hQ : Nat.card Q ≤ 2^z) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N*Nat.card Q) ≤
      2^(r^2*z+c*(z+1).choose 2) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let P : Sylow 2 Q := default
  let u := (Nat.card Q).factorization 2
  have hP : Nat.card P = 2^u := P.card_eq_multiplicity
  have hi : (Nat.card N).Coprime P.index := hN ▸ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr P.not_dvd_index).pow_left _
  have hu : u ≤ z := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (hP ▸ (Nat.card_le_card_of_injective P.toSubgroup.subtype Subtype.val_injective).trans hQ)
  obtain ⟨s,hs,hgen⟩ := Group.rank_spec Q
  let q (i : s) : Q := i.val
  have hg : closure (Set.range q) = ⊤ := by
    have hq : Set.range q = (s : Set Q) := Set.ext fun x => ⟨fun ⟨i,hi⟩ => hi ▸ i.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
    rwa [hq]
  let A : Set (s → MulAut N) := Set.univ
  have h := gWith_extension_le_of_central_sylow_defects_of_actions N Q q hg A P hP hi
  have hcover := Higman.gWith_le_of_order_cover (P := fun E => Nonempty (GroupExtension N E Q))
    (n := Nat.card N*Nat.card Q) (Q := fun E => ∃ S : GroupExtension N E Q, ∃ l : s → E,
      (∀ i, S.rightHom (l i) = q i) ∧ (fun i => S.conjAct (l i)) ∈ A) (by
        rintro E _ ⟨S⟩
        choose l hl using fun i => S.rightHom_surjective (q i)
        exact ⟨S,l,hl,Set.mem_univ _⟩)
  apply (hcover.trans h).trans
  have ha : Nat.card A ≤ 2^(r^2*z) := by
    rw [show Nat.card A = Nat.card (s → MulAut N) from Nat.card_congr (Equiv.Set.univ _),
      Nat.card_fun,Nat.card_eq_fintype_card (α := ↥s),Fintype.card_coe,hs]
    simpa only [pow_two,←pow_mul] using
      (Nat.pow_le_pow_left (card_mulAut_le_of_card_two_pow N hN) _).trans
        (Nat.pow_le_pow_right (pow_pos (Nat.two_pow_pos r) r) (rank_le_order_bits Q hQ))
  rw [pow_add,pow_mul 2 c]
  exact Nat.mul_le_mul ha ((Nat.pow_le_pow_left hc _).trans
    (Nat.pow_le_pow_right (Nat.two_pow_pos c) (Nat.choose_le_choose 2 (by omega))))

/-- All realized extensions of these orders pay for their actions and their central
relator coordinates, including the nonsplit ones. -/
theorem gWith_smallCenterKernelOrders_le {r c z v : ℕ} (hv : v ≤ 2^z) :
    gWith (HasSmallCenterKernelOrders r c v) (2^r*v) ≤ g (2^r)*(g v*2^(r^2*z+c*(z+1).choose 2)) := by
  apply gWith_by_kernel_le
  · rintro N N' E e ⟨hc,Q,hQ,⟨S⟩⟩
    exact ⟨(Nat.card_congr (Subgroup.centerCongr e).toEquiv).le.trans hc,Q,hQ,⟨changeKernel e S⟩⟩
  · intro N hN
    by_cases hc : Nat.card (center N) ≤ 2^c
    · apply (Higman.gWith_le_of_order_cover (Q := fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = v ∧
        Nonempty (GroupExtension N E Q)) (fun _ _ h => h.2)).trans
      apply gWith_by_kernel_le
      · rintro Q Q' E e ⟨S⟩
        exact ⟨changeQuotient e.symm S⟩
      · intro Q hQ
        simpa only [hN,hQ] using gWith_fixed_small_center_kernel_le N Q hN hc (hQ.trans_le hv)
    · simp [gWith,hc]

end Erdos1160

/-- info: 'Erdos1160.gWith_smallCenterKernelOrders_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_smallCenterKernelOrders_le

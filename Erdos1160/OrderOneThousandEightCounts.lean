module

public import Erdos1160.NormalPrime

import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.OrderFiveHundredFourNormalizerCosetBound
import Erdos1160.OrderFourHundredFiftyActions
import Erdos1160.OrderOneHundredFortyFour
import Erdos1160.OrderOneHundredTwelve
import Erdos1160.OrderThreeHundredThirtySix
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.OrderTwoHundredFiftyTwo
import Erdos1160.PrimeSquareAutOrder
import all Erdos1160.SmallOddCoreCatalog

/-!
# Normal subgroup counts at order 1008

Prime kernels use the complementary Hall split or Sylow restriction.
For kernels of order four and nine, the coprime seven-subgroup acts
trivially on the kernel.
-/

@[expose] public section

namespace Erdos1160

theorem normal_seven_order_one_thousand_eight_le :
    gWith (HasNormalPrime 7) 1008 ≤ 2490048 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact (normal_prime_classes_le 7 144 (by decide)).trans
    (Nat.mul_le_mul_left 144 g_one_hundred_forty_four_le)

private theorem card_actions_on_three_at_three_hundred_thirty_six_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 336) : Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ 16 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hAut : Nat.card (MulAut (CyclicPrime 3)) = 2 := cyclicPrime_aut_card 3
  let : IsCyclic (MulAut (CyclicPrime 3)) := isCyclic_of_prime_card hAut
  let : CommGroup (MulAut (CyclicPrime 3)) :=
    { (inferInstance : Group (MulAut (CyclicPrime 3))) with
      mul_comm := IsCyclic.isMulCommutative.is_comm.comm }
  let P : Sylow 2 Q := default
  have hP : Nat.card P = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 21) hQ (by decide)).1
  let res (φ : Q →* MulAut (CyclicPrime 3)) := φ.comp P.toSubgroup.subtype
  have hres : Function.Injective res := by
    intro f g hfg
    let δ := f / g
    have hPle : P.toSubgroup ≤ δ.ker := by
      intro x hx
      change f x / g x = 1
      exact div_eq_one.mpr (DFunLike.congr_fun hfg (⟨x, hx⟩ : P))
    have hd := Subgroup.card_dvd_of_le hPle
    rw [hP] at hd
    have hcard := Subgroup.card_ker_mul_card_range δ
    have hrange := δ.range.card_subgroup_dvd_card
    rw [hAut] at hrange
    rcases (Nat.dvd_prime Nat.prime_two).mp hrange with hr | hr
    · have hb := δ.range.eq_bot_of_card_eq hr
      apply MonoidHom.ext
      intro x
      have hx : δ x ∈ δ.range := ⟨x, rfl⟩
      rw [hb, Subgroup.mem_bot] at hx
      change f x / g x = 1 at hx
      exact div_eq_one.mp hx
    · rw [hr, hQ] at hcard
      omega
  let : Finite (MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 3) => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let : Finite (P →* MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun f : P →* MulAut (CyclicPrime 3) => (f : P → MulAut (CyclicPrime 3))) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective res hres).trans ((card_actions_on_prime_le 3 P).trans_eq hP)

theorem normal_three_order_one_thousand_eight_le :
    gWith HasNormalThree 1008 ≤ 21664512 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := normal_prime_le_of_fixed_quotient_bound 3 336 48 fun Q hQ => by
    have hA := card_actions_on_three_at_three_hundred_thirty_six_le Q hQ
    have he := prime_kernel_extensions_le_of_sylow_restriction 3 112 1 16 Q hQ (by decide) hA
    have hbound : 16 * 3 ^ ((1 : ℕ) + 1).choose 2 = 48 := by decide
    simpa only [hQ, hbound] using he
  exact h.trans (Nat.mul_le_mul_left 48 g_three_hundred_thirty_six_le)

theorem normal_two_order_one_thousand_eight_le :
    gWith (HasNormalPrime 2) 1008 ≤ 55928320 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := normal_prime_le_of_fixed_quotient_bound 2 504 64 fun Q hQ => by
    have hA : Nat.card (Q →* MulAut (CyclicPrime 2)) ≤ 1 := by
      have ha := card_monoidHom_le_pow_rank (P := Q) (Q := MulAut (CyclicPrime 2))
      rw [cyclicPrime_aut_card, show (2 : ℕ) - 1 = 1 by decide, one_pow] at ha
      exact ha
    have he := prime_kernel_extensions_le_of_sylow_restriction 2 63 3 1 Q hQ (by decide) hA
    have hbound : 1 * 2 ^ ((3 : ℕ) + 1).choose 2 = 64 := by decide
    simpa only [hQ, hbound] using he
  exact h.trans (Nat.mul_le_mul_left 64 g_five_hundred_four_le_873880)

private theorem hom_eq_one_from_order_seven {P D : Type} [Group P] [Finite P] [Group D] [Finite D]
    (hP : Nat.card P = 7) (hd : ¬ 7 ∣ Nat.card D) (φ : P →* D) (x : P) : φ x = 1 := by
  have h₁ : orderOf (φ x) ∣ 7 := (orderOf_map_dvd φ x).trans (hP ▸ orderOf_dvd_natCard x)
  have h₂ : orderOf (φ x) ∣ Nat.card D := orderOf_dvd_natCard (φ x)
  exact orderOf_eq_one_iff.mp (((Nat.dvd_prime Nat.prime_seven).mp h₁).resolve_right
    (fun h => hd (h ▸ h₂)))

private theorem split_nine_order_one_thousand_eight_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 9) (hQ : Nat.card Q = 112) :
    gWith (HasSplitPresentation N Q) 1008 ≤ 65536 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let P : Sylow 2 Q := default
  let R : Sylow 7 Q := default
  have hP : Nat.card P = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 7) hQ (by decide)).1
  have hR : Nat.card R = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 16) hQ (by decide)).1
  have hcomp : P.toSubgroup.IsComplement' R.toSubgroup :=
    Subgroup.isComplement'_of_coprime (by rw [hP, hR, hQ]) (by rw [hP, hR]; decide)
  have hgen : Subgroup.closure ((P.toSubgroup : Set Q) ∪ (R.toSubgroup : Set Q)) = ⊤ := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
    exact hcomp.sup_eq_top
  let S : Sylow 2 (MulAut N) := default
  have hS : Nat.card S ≤ 16 := card_aut_sylow_two_le_of_nine hN S
  have hAut : Nat.card (MulAut N) ∣ 48 := card_mulAut_prime_square_dvd Nat.prime_three hN
  have hnot : ¬ 7 ∣ Nat.card (MulAut N) := fun h => (by decide : ¬ 7 ∣ 48) (h.trans hAut)
  let : Finite (R →* MulAut N) := Finite.of_injective
    (fun f : R →* MulAut N => (f : R → MulAut N)) DFunLike.coe_injective
  have hRh : Nat.card (R →* MulAut N) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr
    ⟨fun f g => MonoidHom.ext fun x =>
      (hom_eq_one_from_order_seven hR hnot f x).trans (hom_eq_one_from_order_seven hR hnot g x).symm⟩
  have hPh : Nat.card (P →* S) ≤ 65536 := card_monoidHom_le_card_pow_rank.trans
    ((Nat.pow_le_pow_left hS _).trans
      (Nat.pow_le_pow_right (by decide) (rank_le_of_card_two_pow (a := 4) P hP)))
  exact (gWith_split_le_of_sylow_restricted_action_hom_count N Q 1008
    P.toSubgroup R.toSubgroup hgen P.isPGroup' S).trans (Nat.mul_le_mul hPh hRh)

theorem normal_nine_order_one_thousand_eight_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 1008 ≤
      33030144 := by
  let A (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 9 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 112 ∧ True ∧ HasSplitPresentation N Q E
  have hcover : classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 1008 ⊆
      classesWith A 1008 := by
    rintro _ ⟨G, ⟨hG, N, hnorm, hN⟩, rfl⟩
    let : N.Normal := hnorm
    have hidx : N.index = 112 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    exact ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q, hQ.symm.index_eq_card.symm.trans hidx,
      trivial, _, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩, rfl⟩
  have hA : gWith A 1008 ≤ g 9 * (g 112 * 65536) :=
    gWith_split_le_of_kernel_and_complement_bounds 9 112 1008 65536
      (fun _ => True) (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => split_nine_order_one_thousand_eight_le N Q hN hQ)
  rw [g_nine] at hA
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hA.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ g_one_hundred_twelve_le_two_hundred_fifty_two)))

private theorem card_actions_of_order_two_hundred_fifty_two_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 4) (hQ : Nat.card Q = 252) : Nat.card (Q →* MulAut N) ≤ 1296 := by
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut N) ∣ 6 := card_mulAut_prime_square_dvd Nat.prime_two hN
  have hnot : ¬ 7 ∣ Nat.card (MulAut N) := fun h => (by decide : ¬ 7 ∣ 6) (h.trans hAut)
  obtain ⟨P, hnorm, hP⟩ := exists_normal_seven_of_card_two_hundred_fifty_two hQ
  let : P.Normal := hnorm
  have hquot : Nat.card (Q ⧸ P) = 36 := by
    have h := P.card_mul_index
    rw [P.index_eq_card, hP, hQ] at h
    omega
  let code (φ : Q →* MulAut N) : Q ⧸ P →* MulAut N :=
    QuotientGroup.lift P φ fun x hx =>
      MonoidHom.mem_ker.mpr (hom_eq_one_from_order_seven hP hnot (φ.comp P.subtype) ⟨x, hx⟩)
  have hinj : Function.Injective code := by
    intro f g h
    exact MonoidHom.ext fun x => congrArg (fun a : Q ⧸ P →* MulAut N => a (QuotientGroup.mk x)) h
  let : Finite (Q ⧸ P →* MulAut N) := Finite.of_injective
    (fun f : Q ⧸ P →* MulAut N => (f : Q ⧸ P → MulAut N)) DFunLike.coe_injective
  have hrank := rank_le_prime_factor_length (Q ⧸ P)
  rw [hquot] at hrank
  have hr : Group.rank (Q ⧸ P) ≤ 4 := hrank.trans (by decide +kernel)
  exact (Nat.card_le_card_of_injective code hinj).trans
    (card_monoidHom_le_card_pow_rank.trans
      ((Nat.pow_le_pow_left (Nat.le_of_dvd (by decide) hAut) _).trans
        (Nat.pow_le_pow_right (by decide) hr)))

private theorem four_kernel_fixed_extension_order_one_thousand_eight_le
    (N Q : FiniteGrp.{0}) (hN : Nat.card N = 4) (hQ : Nat.card Q = 252) :
    gWith (fun G => Nonempty (GroupExtension N G Q)) 1008 ≤ 82944 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsMulCommutative N := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hN
  let : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
  let P : Sylow 2 Q := default
  obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 63) hQ (by decide)
  have hcop : (Nat.card N).Coprime P.index := by rw [hN, hidx]; decide
  have h := gWith_abelian_extension_le_of_action_cover N Q P.toSubgroup hP hcop
    Set.univ (fun _ _ => ⟨1, Set.mem_univ _⟩)
  rw [Nat.card_congr (Equiv.Set.univ _), hN, hQ] at h
  exact h.trans (Nat.mul_le_mul_right _ (card_actions_of_order_two_hundred_fifty_two_le N Q hN hQ))

theorem normal_four_order_one_thousand_eight_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) 1008 ≤
      298598400 := by
  let A (E : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 252 ∧ True ∧
    ExtensionOfKernelOrder 4 Q E
  have hcover : classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) 1008 ⊆
      classesWith A 1008 := by
    rintro _ ⟨G, ⟨hG, N, hnorm, hN⟩, rfl⟩
    let : N.Normal := hnorm
    have hQ : Nat.card (G ⧸ N) = 252 := by
      have h := N.card_mul_index
      rw [N.index_eq_card, hN, hG] at h
      omega
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial,
      hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)⟩, rfl⟩
  have hQ (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 252) :
      gWith (ExtensionOfKernelOrder 4 Q) 1008 ≤ 165888 := by
    have h := gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q)) 4 1008 82944
      (fun _ _ _ e ⟨T⟩ => ⟨changeKernel e T⟩)
      (fun N hN => four_kernel_fixed_extension_order_one_thousand_eight_le N Q hN hQ)
    have h4 : g 4 = 2 := g_prime_sq Nat.prime_two
    change gWith (ExtensionOfKernelOrder 4 Q) 1008 ≤ 165888
    rw [h4] at h
    exact h
  have hA := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
    4 252 165888 (fun Q h _ => hQ Q h)
  have hg : gWith (fun _ => True) 252 = g 252 := by simp [gWith, g]
  rw [hg] at hA
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hA.trans (Nat.mul_le_mul_right 165888 g_two_hundred_fifty_two_le))

end Erdos1160

/-- info: 'Erdos1160.normal_seven_order_one_thousand_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_seven_order_one_thousand_eight_le

/-- info: 'Erdos1160.normal_three_order_one_thousand_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_order_one_thousand_eight_le

/-- info: 'Erdos1160.normal_two_order_one_thousand_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_two_order_one_thousand_eight_le

/-- info: 'Erdos1160.normal_nine_order_one_thousand_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_nine_order_one_thousand_eight_le

/-- info: 'Erdos1160.normal_four_order_one_thousand_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_four_order_one_thousand_eight_le

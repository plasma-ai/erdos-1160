module

public import Erdos1160.NormalPrime
import Erdos1160.AbelianExtensionSylowCount
import Erdos1160.OrderFiveHundredFortySylow
import Erdos1160.OrderOneHundredEight
import Erdos1160.OrderSixty
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.SplitActionCount
import all Erdos1160.FullIndexPrimeSylowCount

/-!
# Groups of order five hundred forty

In the normal order-five family an action factors through a quotient of
order at most four. In the normal order-nine family the quotient action
kills a Sylow five subgroup, and the extensions are determined on a
Sylow three subgroup of the quotient.
-/

@[expose] public section

namespace Erdos1160

private theorem card_actions_on_nine_at_sixty_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 9) (hQ : Nat.card Q = 60) :
    Nat.card (Q →* MulAut N) ≤ 48 ^ 3 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 Q := default
  have hP : Nat.card P = 5 ∧ P.index = 12 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 12) hQ (by decide)
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut N) ∣ 48 := card_mulAut_prime_square_dvd Nat.prime_three hN
  let T := Subgroup.normalClosure (P : Set Q)
  have hPT : (P : Subgroup Q) ≤ T := Subgroup.subset_normalClosure
  have hkill (f : Q →* MulAut N) : T ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    have h5 : orderOf (f x) ∣ 5 :=
      (orderOf_map_dvd f x).trans (hP.1 ▸ (P : Subgroup Q).orderOf_dvd_natCard hx)
    have h48 : orderOf (f x) ∣ 48 := (orderOf_dvd_natCard (f x)).trans hAut
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (by decide) h5 h48))
  let : Finite ((Q ⧸ T) →* MulAut N) := Finite.of_injective
    (fun f : (Q ⧸ T) →* MulAut N => (f : (Q ⧸ T) → MulAut N)) DFunLike.coe_injective
  let lift (f : Q →* MulAut N) : (Q ⧸ T) →* MulAut N := QuotientGroup.lift T f (hkill f)
  have hlift : Function.Injective lift := by
    intro f g he
    exact MonoidHom.ext fun x => DFunLike.congr_fun he (QuotientGroup.mk' T x)
  have hdvd : Nat.card (Q ⧸ T) ∣ 12 := by
    rw [← T.index_eq_card, ← hP.2]
    exact Subgroup.index_dvd_of_le hPT
  have htest : ∀ d : Fin 13, (d : ℕ) ∣ 12 → (d : ℕ).primeFactorsList.length ≤ 3 := by
    decide +kernel
  have hlen : (Nat.card (Q ⧸ T)).primeFactorsList.length ≤ 3 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)⟩ hdvd
  calc
    _ ≤ Nat.card ((Q ⧸ T) →* MulAut N) := Nat.card_le_card_of_injective lift hlift
    _ ≤ Nat.card (MulAut N) ^ Group.rank (Q ⧸ T) := card_monoidHom_le_card_pow_rank
    _ ≤ 48 ^ Group.rank (Q ⧸ T) := Nat.pow_le_pow_left (Nat.le_of_dvd (by decide) hAut) _
    _ ≤ 48 ^ 3 := Nat.pow_le_pow_right (by decide) (rank_le_prime_factor_length _ |>.trans hlen)

private theorem order_nine_extensions_of_sixty_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 60) :
    gWith (ExtensionOfKernelOrder 9 Q) 540 ≤ 1990656 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 Q := default
  obtain ⟨hP, hidx⟩ : Nat.card P = 3 ^ 1 ∧ P.index = 20 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 20) hQ (by decide)
  have h := gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q)) 9 540 995328
  refine (h (fun N N' E e hS => ⟨changeKernel e hS.some⟩) ?_).trans_eq ?_
  · intro N hN
    let : IsMulCommutative N := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hN
    let : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
    have hbound := gWith_abelian_extension_le_of_action_cover N Q (p := 3) (n := 1)
      (P : Subgroup Q) hP (by rw [hN, hidx]; decide) Set.univ (fun _ _ => ⟨1, Set.mem_univ _⟩)
    rw [Nat.card_coe_set_eq, Set.ncard_univ, hN, hQ] at hbound
    change gWith (fun E => Nonempty (GroupExtension N E Q)) 540 ≤
      Nat.card (Q →* MulAut N) * 9 at hbound
    exact hbound.trans (Nat.mul_le_mul_right 9 (card_actions_on_nine_at_sixty_le N Q hN hQ))
  · rw [show g 9 = 2 from g_prime_sq Nat.prime_three]

/-- At most 57,731,100 isomorphism classes have order 540. -/
theorem g_five_hundred_forty_le : g 540 ≤ 57731100 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := classesWith (HasNormalPrime 5) 540
  let B := classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 540
  let C (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 60 ∧ True ∧ ExtensionOfKernelOrder 9 Q G
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 540} ⊆ A ∪ B := by
    rintro x ⟨G, hG, rfl⟩
    rcases order540_normal_five_or_nine hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 4 * g 108 := by
    apply normal_prime_classes_le_of_actions_le 5 108 4 (by decide)
    intro Q hQ
    let P : Sylow 3 Q := default
    have hP : Nat.card P = 27 ∧ P.index = 4 :=
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 4) hQ (by decide)
    exact (card_actions_on_prime_le_index_of_coprime 5 (P : Subgroup Q)
      (by rw [hP.1]; decide)).trans_eq hP.2
  have hBC : B ⊆ classesWith C 540 := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    have hQ : Nat.card (G ⧸ N) = 60 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial,
      hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)⟩, rfl⟩
  have hB : B.ncard ≤ g 60 * 1990656 := by
    have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
      9 60 1990656 (fun Q hQ _ => order_nine_extensions_of_sixty_le Q hQ)
    have hg : gWith (fun _ => True) 60 = g 60 := by simp [gWith, g]
    rw [hg] at h
    exact (Set.ncard_le_ncard hBC (classesWith_finite _ _)).trans h
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 4 * g 108 + g 60 * 1990656 := Nat.add_le_add hA hB
    _ ≤ 57731100 := Nat.add_le_add
      (Nat.mul_le_mul_left 4 g_one_hundred_eight_le_519)
      (Nat.mul_le_mul_right 1990656 g_sixty_le_twenty_nine)

end Erdos1160

/-- info: 'Erdos1160.g_five_hundred_forty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_five_hundred_forty_le

module

public import Erdos1160.PrimeSquareSylowSplitCount
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.ElementaryTwoCyclicActions
import Erdos1160.OrderEightRank
import Erdos1160.OrderTwoHundredElementaryPlaneActions

/-!
# An upper bound for groups of order two hundred

The Sylow five subgroup is normal. The complement either has at most two
generators or is elementary abelian of order eight. The first case uses
the Sylow two automorphism bound, and the second uses action representatives
for each prime-square kernel.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev E8 := Multiplicative (Fin 3 → ZMod 2)
private abbrev C25 := Multiplicative (ZMod 25)
private abbrev E25 := Multiplicative (ZMod 5 × ZMod 5)

private theorem gWith_split_congr_kernel {N N' Q : FiniteGrp.{0}} (e : N ≃* N') (n : ℕ) :
    gWith (HasSplitPresentation N Q) n = gWith (HasSplitPresentation N' Q) n := by
  have h (E : FiniteGrp.{0}) : HasSplitPresentation N Q E ↔ HasSplitPresentation N' Q E := by
    constructor
    · rintro ⟨φ, ⟨u⟩⟩
      exact ⟨_, ⟨u.trans (SemidirectProduct.congr' e (MulEquiv.refl Q))⟩⟩
    · rintro ⟨φ, ⟨u⟩⟩
      exact ⟨_, ⟨u.trans (SemidirectProduct.congr' e.symm (MulEquiv.refl Q))⟩⟩
  simp only [gWith, h]

private theorem split_elementary_eight_le (N : FiniteGrp.{0}) (hN : Nat.card N = 25) :
    gWith (HasSplitPresentation N (FiniteGrp.of E8)) 200 ≤ 3072 := by
  rcases order_prime_square_models Nat.prime_five N hN with h | h <;> obtain ⟨e⟩ := h
  · rw [gWith_split_congr_kernel (N' := FiniteGrp.of C25) e]
    apply gWith_split_le_of_representatives
    obtain ⟨A, hA, rep, hsize, hrep⟩ := exists_order_two_hundred_elementary_cyclic_action_representatives
    exact ⟨A, hA, rep, hsize.trans (by decide), hrep⟩
  · rw [gWith_split_congr_kernel (N' := FiniteGrp.of E25) e]
    apply gWith_split_le_of_representatives
    obtain ⟨rep, hrep⟩ := exists_representatives_order_eight_elementary_five_plane_actions
    exact ⟨Fin 3072, inferInstance, rep, (Nat.card_fin 3072).le, hrep⟩

/-- At most 16384 isomorphism classes of groups have order two hundred. -/
theorem g_two_hundred_le : g 200 ≤ 16384 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Small (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 25 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 8 ∧ Group.rank Q ≤ 2 ∧ HasSplitPresentation N Q E
  let Elem (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 25 ∧
    HasSplitPresentation N (FiniteGrp.of E8) E
  let A := classesWith Small 200
  let B := classesWith Elem 200
  have hcount (d : ℕ) (hd : d ∣ 8) (hm : d ≡ 1 [MOD 5]) : d = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
    change d % 5 = 1 % 5 at hm
    have hcases : d = 1 ∨ d = 6 := by omega
    rcases hcases with rfl | rfl
    · rfl
    · exact ((by decide : ¬ 6 ∣ 8) hd).elim
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 200} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, Q, hQ, h⟩ :=
      split_of_card_prime_pow_mul_of_unique_sylow_count (p := 5) (a := 2)
        (by decide : Nat.Coprime 5 8) hcount G hG
    rcases rank_le_two_or_mulEquiv_elementary_eight Q hQ with hr | he
    · exact Or.inl ⟨G, ⟨hG, N, hN, Q, hQ, hr, h⟩, rfl⟩
    · obtain ⟨e⟩ := he
      obtain ⟨φ, ⟨u⟩⟩ := h
      have hp : ∃ ψ : E8 →* MulAut N, Nonempty (G ≃* N ⋊[ψ] E8) :=
        ⟨_, ⟨u.trans (SemidirectProduct.congr' (MulEquiv.refl N) e)⟩⟩
      exact Or.inr ⟨G, ⟨hG, N, hN, hp⟩, rfl⟩
  have hA : A.ncard ≤ g 25 * (g 8 * 1024) := by
    apply gWith_split_le_of_kernel_and_complement_bounds 25 8 200 1024 (fun Q => Group.rank Q ≤ 2)
    · intro Q Q' e hr
      exact (Group.rank_congr e).trans_le hr
    · intro N Q hN hQ hr
      let : Finite (MulAut N) := Finite.of_injective
        (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
      let S : Sylow 2 (MulAut N) := default
      have hp : IsPGroup 2 Q := IsPGroup.of_card (n := 3) hQ
      exact gWith_split_le_of_sylow_aut N Q 200 32 2 hp hr S
        (card_sylow_two_mulAut_twenty_five_le hN S) (by decide)
  have hB : B.ncard ≤ g 25 * 3072 :=
    gWith_split_le_of_fixed_complement_bound (FiniteGrp.of E8) 25 200 3072 split_elementary_eight_le
  have hfin : (A ∪ B).Finite :=
    (classesWith_finite Small 200).union (classesWith_finite Elem 200)
  have hsmall := hA.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g_eight_le_five))
  have hg25 : g 25 = 2 := g_prime_sq Nat.prime_five
  rw [hg25] at hsmall hB
  exact (Set.ncard_le_ncard hcover hfin).trans
    ((Set.ncard_union_le A B).trans (Nat.add_le_add hsmall hB))

/-- info: 'Erdos1160.g_two_hundred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_two_hundred_le

end Erdos1160

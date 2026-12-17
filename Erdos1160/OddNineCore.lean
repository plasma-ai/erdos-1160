module

public import Erdos1160.HallNineFixedRelatorCount
public import Erdos1160.Order9216CoreCount
import all Erdos1160.Order9216CoreCount
import all Erdos1160.Order1152SylowCore
import all Erdos1160.Order1152CoreQuotientCount
import all Erdos1160.Order2304NormalSubgroups
import all Erdos1160.Order3072DihedralLangCount
import all Erdos1160.Order768NormalSylowBudget
import all Erdos1160.Order3584Count
import Erdos1160.SolvableOddCoreGenerators
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Normal subgroups and extensions for groups of odd part nine

In the absence of a normal Sylow two-subgroup and of normal subgroups
of order three or nine, pass to the quotient by the largest normal
two-subgroup. Its two-part is at most sixteen. For a fixed kernel and
quotient, bound the odd action, the lifts of the binary generators and
the choices of the relators in the fixed subgroup.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160.OddNine

/-- An order-nine complement has at most two generators. Normalize both
images into a fixed Sylow three-subgroup of the automorphism group. -/
theorem normal_two_le (a B : ℕ) (hB₀ : 0 < B)
    (hpart : ∀ r : Fin (a + 1), 3 ^ (r.val / 2 + (r.val / 2).factorial.factorization 3) ≤ B) :
    gWith HasNormalSylowTwo (2 ^ a * 9) ≤ g (2 ^ a) * (2 * B ^ 2) := by
  let R (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ a ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 9 ∧ True ∧ HasSplitPresentation N Q E
  have hcover : classesWith HasNormalSylowTwo (2 ^ a * 9) ⊆ classesWith R (2 ^ a * 9) := by
    rintro _ ⟨G, ⟨hG, h⟩, rfl⟩
    obtain ⟨N, hN, Q, hQ, hsplit⟩ := exists_odd_nine_split_of_normal_two a G hG h
    exact ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hsplit⟩, rfl⟩
  have hB (N Q : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ a) (hQ : Nat.card Q = 9) :
      gWith (HasSplitPresentation N Q) (2 ^ a * 9) ≤ B ^ 2 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 3 (MulAut N) := default
    have hR := rank_le_of_card_two_pow N (a := a) hN
    have hS : Nat.card S ≤ B :=
      (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
        (IsPGroup.of_card (n := a) hN) S)).trans (hpart ⟨Group.rank N, Nat.lt_succ_of_le hR⟩)
    exact gWith_split_le_of_sylow_aut N Q (2 ^ a * 9) B 2 (IsPGroup.of_card (n := 2) hQ)
      (rank_le_two_of_card_prime_sq Nat.prime_three hQ) S hS hB₀
  have hR := gWith_split_le_of_kernel_and_complement_bounds
    (2 ^ a) 9 (2 ^ a * 9) (B ^ 2) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun N Q hN hQ _ => hB N Q hN hQ)
  calc
    _ ≤ gWith R (2 ^ a * 9) := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g (2 ^ a) * (g 9 * B ^ 2) := hR
    _ ≤ g (2 ^ a) * (2 * B ^ 2) := by rw [g_nine]

/-- Identify the possible sizes and minimum generator rank of the core. -/
private theorem normal_cases {a : ℕ} (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ a * 9) :
    HasNormalSylowTwo G ∨ HasNormalPrime 3 G ∨
      (∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9) ∨
      ∃ b, (1 ≤ b ∧ b ≤ 4) ∧ ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) ∧
        4 ≤ Group.rank N ∧ CoreQuotientExtension b N G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_nine (a := a) hG
  let P : Sylow 2 G := default
  let K := P.normalCore
  by_cases hnormal : HasNormalSylowTwo G
  · exact Or.inl hnormal
  by_cases hthree : HasNormalPrime 3 G
  · exact Or.inr (Or.inl hthree)
  by_cases hnine : ∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9
  · exact Or.inr (Or.inr (Or.inl hnine))
  obtain ⟨b, hba, hQ, hb4⟩ := exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen P
    (a := a) (Or.inl rfl) hG
  have hKcard : Nat.card K = 2 ^ (a - b) := by
    have hM := K.card_mul_index
    rw [K.index_eq_card, hQ, hG] at hM
    have hpow : 2 ^ (a - b) * (2 ^ b * 9) = 2 ^ a * 9 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hba]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hM.trans hpow.symm)
  have hb1 : 1 ≤ b := by
    by_contra! hb
    have hb0 : b = 0 := by omega
    have hPcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := a) hG
      (show ¬ 2 ∣ 9 by decide)).1
    have hKP : K = P.toSubgroup := Subgroup.eq_of_le_of_card_ge P.normalCore_le (by
      rw [hPcard, hKcard, hb0, Nat.sub_zero])
    exact hnormal ⟨P, hKP ▸ inferInstanceAs K.Normal⟩
  have hcore (N : Subgroup (G ⧸ K)) (hn : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ := by
    let : N.Normal := hn
    exact normal_pgroup_eq_bot_sylowCore_quotient P N hp
  obtain ⟨H, hHn, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen
      (a := b) (q := 9) (Or.inl rfl) hQ hcore
  let : H.Normal := hHn
  have hKpow : IsPGroup 2 K := IsPGroup.of_card hKcard
  have hA : 9 ∣ Nat.card (MulAut K) := by
    by_contra h
    obtain ⟨L, hLnormal, hL⟩ :=
      exists_normal_three_or_nine_over_normal_two K hKpow h H hH
    rcases hL with hL | hL
    · exact hthree ⟨L, hLnormal, hL⟩
    · exact hnine ⟨L, hLnormal, hL⟩
  have hr := rank_four_le_of_nine_dvd_mulAut hKpow hA
  have hcases : 1 ≤ b ∧ b ≤ 4 := ⟨hb1, hb4⟩
  have hsol : Group.IsSolvable (G ⧸ K) := (isSolvable_iff_sylow_core_quotient P).mp inferInstance
  exact Or.inr (Or.inr (Or.inr ⟨b, hcases, FiniteGrp.of K, hKcard, hr,
    FiniteGrp.of (G ⧸ K), hQ, ⟨hsol, hcore⟩, hthree, hnine, ⟨H, hHn, hH⟩,
    ⟨extensionOfQuotient K (MulEquiv.refl _)⟩⟩))

private theorem fixed_quotient_le (N Q : FiniteGrp.{0}) {a b B D C : ℕ} (hba : b ≤ a)
    (hN : Nat.card N = 2 ^ (a - b))
    (hQ : Nat.card Q = 2 ^ b * 9) (hfree : CoreFreeSolvable Q)
    (hS : ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 9 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ (a - b) ≤ 16 * C) :
    gWith (Order1152CoreExtension N Q) (2 ^ a * 9) ≤
      B ^ 2 * D ^ min b 2 * C ^ (b + 1).choose 2 := by
  let : Group.IsSolvable Q := hfree.1
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hHn, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen (Or.inl rfl) hQ hfree.2
  let : H.Normal := hHn
  let T : Sylow 2 Q := default
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hQ (by decide : ¬ 2 ∣ 9)).1
  have hcop : (2 ^ b).Coprime 9 := (by decide : Nat.Coprime 2 9).pow_left b
  have hcomp : (T : Subgroup Q).IsComplement' H :=
    Subgroup.isComplement'_of_coprime (by rw [hT, hH, hQ]) (by rw [hT, hH]; exact hcop)
  let φ : T →* MulAut H :=
    H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  let e : Q ≃* H ⋊[φ] T := (SemidirectProduct.mulEquivSubgroup hcomp.symm).symm
  have hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 2 ^ a * 9 := by
    rw [Nat.card_congr e.symm.toEquiv, hN, hQ, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hba]
  obtain ⟨z, hz⟩ :=
    exists_generators_sylow_two_of_solvable_odd_nine_or_fifteen T (Or.inl rfl) hQ hfree.2
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := hall_nine_semidirect_core_le_fixed_relators N H T (Fin (min b 2)) φ z hz
    hN hH T.isPGroup' (a := a) hT hsize hS hR hfixed
  rw [Nat.card_fin] at h
  have hcover := Higman.gWith_le_of_order_cover (P := Order1152CoreExtension N Q)
    (Q := fun E => ¬ HasNormalPrime 3 E ∧
      (¬ ∃ L : Subgroup E, L.Normal ∧ Nat.card L = 9) ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) (n := 2 ^ a * 9) (by
        rintro E _ ⟨hthree, hnine, _, ⟨S⟩⟩
        exact ⟨hthree, hnine, ⟨changeQuotient e S⟩⟩)
  exact hcover.trans h

/-- Sum the extension bound over a family of kernels and all possible quotients. -/
private theorem core_count_le (R : FiniteGrp.{0} → Prop) {a b B D C : ℕ} (hba : b ≤ a)
    (hfixed : 2 ^ (a - b) ≤ 16 * C)
    (hsylow : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) → R N →
      ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hnormalizer : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) → R N →
      ∀ U : Subgroup (MulAut N), Nat.card U = 9 → Nat.card (normalizerSylowTwo U) ≤ D) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) ∧ R N ∧
      CoreQuotientExtension b N E) (2 ^ a * 9) ≤ gWith R (2 ^ (a - b)) *
      (gWith CoreFreeSolvable (2 ^ b * 9) * (B ^ 2 * D ^ min b 2 * C ^ (b + 1).choose 2)) := by
  apply gWith_by_restricted_kernel_le R (CoreQuotientExtension b)
  · rintro N N' E e ⟨Q, hQ, hfree, hthree, hnine, hH, ⟨S⟩⟩
    exact ⟨Q, hQ, hfree, hthree, hnine, hH, ⟨changeKernel e S⟩⟩
  · intro N hN hR
    have h := gWith_by_restricted_kernel_le CoreFreeSolvable (Order1152CoreExtension N)
      (2 ^ b * 9) (2 ^ a * 9) _ (order1152_core_quotient_transport N)
      (fun Q hQ hfree => fixed_quotient_le N Q hba hN hQ hfree
        (hsylow N hN hR) (hnormalizer N hN hR) hfixed)
    exact h

end Erdos1160.OddNine

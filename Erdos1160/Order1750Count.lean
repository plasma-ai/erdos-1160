module

public import Erdos1160.Classes
import Erdos1160.FrattiniCoprimeSylow
import Erdos1160.PrimeCofactor
import Erdos1160.PrimeCubeCount
import Erdos1160.PrimeSquareSylowSplitCount
import Erdos1160.PrimeTimesSmaller
import Erdos1160.QuinaryFrattini
import Erdos1160.SylowActionCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Groups of order 1750

The order-125 Sylow subgroup is normal. Its coprime complement has order
fourteen, and its action factors through a quotient of order two.
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

private theorem card_sylow_seven_mulAut_order125_le {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 125) (S : Sylow 7 (MulAut K)) : Nat.card S ≤ 1 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  apply card_sylow_mulAut_le_of_prime_power (p := 5) (a := 3) (by decide) hK S
  intro d hd
  rw [Matrix.card_GL_field (𝔽 := ZMod 5), ZMod.card]
  interval_cases d <;> decide +kernel

private theorem order1750_fixed_split_le (K Q : FiniteGrp.{0})
    (hK : Nat.card K = 125) (hQ : Nat.card Q = 14) :
    gWith (HasSplitPresentation K Q) 1750 ≤ 128 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Finite (MulAut K) := Finite.of_injective
    (fun e : MulAut K => (e : K → K)) DFunLike.coe_injective
  obtain ⟨N, hnormal, hN⟩ := exists_normal_prime_of_unique_sylow_count
    (p := 7) (m := 2) Nat.prime_seven (by decide) (by
      intro d hd hm
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
      change d % 7 = 1 % 7 at hm
      omega) (show Nat.card Q = 7 * 2 from hQ)
  let : N.Normal := hnormal
  have hindex : Nat.card (Q ⧸ N) = 2 := by
    have h := N.card_mul_index
    rw [hQ, hN, N.index_eq_card] at h
    omega
  let T : Sylow 2 (MulAut K) := default
  let I := (Q ⧸ N) →* T
  let : Finite I := Finite.of_injective (fun f : I => (f : (Q ⧸ N) → T))
    DFunLike.coe_injective
  let ψ (a : I) : Q →* MulAut K :=
    (T.toSubgroup.subtype.comp a).comp (QuotientGroup.mk' N)
  refine gWith_split_le_of_representatives K Q 1750 128 ⟨I, inferInstance, ψ, ?_, ?_⟩
  · have hr := rank_le_of_card_prime_pow (Q ⧸ N) (a := 1) Nat.prime_two hindex
    have hsize : Nat.card T ≤ 128 := card_sylow_two_mulAut_order_one_hundred_twenty_five_le hK T
    exact card_monoidHom_le_card_pow_rank.trans
      ((Nat.pow_le_pow_right Nat.card_pos hr).trans (by simpa only [pow_one] using hsize))
  · intro φ
    have hQ7 : IsPGroup 7 N := IsPGroup.of_card (n := 1) hN
    obtain ⟨R, hR⟩ := (hQ7.map φ).exists_le_sylow
    have hRbot := R.toSubgroup.eq_bot_of_card_le (card_sylow_seven_mulAut_order125_le hK R)
    have hker : N ≤ φ.ker := by
      intro x hx
      exact MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp
        (hRbot ▸ hR (Subgroup.mem_map_of_mem φ hx)))
    obtain ⟨a, b, hab⟩ := exists_conj_hom_into_sylow
      (IsPGroup.of_card (n := 1) hindex) T (QuotientGroup.lift N φ hker)
    have hψ : ψ a = (MulAut.conj b).toMonoidHom.comp φ := by
      ext x y
      change ((T.toSubgroup.subtype.comp a) ((QuotientGroup.mk' N) x)) y = _
      rw [hab]
      rfl
    exact ⟨a, ⟨by rw [hψ]; exact SemidirectProduct.congr' b (MulEquiv.refl Q)⟩⟩

/-- There are at most 33280 isomorphism classes of groups of order 1750. -/
theorem g_order1750_le : g 1750 ≤ 33280 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let X := classesWith (fun E => ∃ K : FiniteGrp.{0}, Nat.card K = 125 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 14 ∧ True ∧ HasSplitPresentation K Q E) 1750
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1750} ⊆ X := by
    rintro _ ⟨G, hG, rfl⟩
    have hcount : ∀ d : Fin 15, d.val ∣ 14 → d.val ≡ 1 [MOD 5] → d.val = 1 := by
      decide +kernel
    obtain ⟨K, hK, Q, hQ, hs⟩ :=
      split_of_card_prime_pow_mul_of_unique_sylow_count (p := 5) (a := 3) (m := 14) (by decide)
        (fun d hd hmod => hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hmod)
        G hG
    exact ⟨G, ⟨hG, K, hK, Q, hQ, trivial, hs⟩, rfl⟩
  have hX := gWith_split_le_of_kernel_and_complement_bounds 125 14 1750 128
    (fun _ => True) (fun _ _ _ _ => trivial) (fun K Q hK hQ _ => order1750_fixed_split_le K Q hK hQ)
  have h125 : g 125 ≤ 130 := g_prime_cube_le Nat.prime_five
  have h14 : g 14 ≤ 2 := g_twice_prime_le_two Nat.prime_seven (by decide)
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 1750}).ncard ≤ 33280
  exact ((Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans hX).trans
    (Nat.mul_le_mul h125 (Nat.mul_le_mul_right 128 h14))

/-- info: 'Erdos1160.g_order1750_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_order1750_le

end Erdos1160

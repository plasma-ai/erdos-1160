module

public import Erdos1160.EvenPrimeSuccessorSylowNormalizer
import Erdos1160.Order792Sylow
import Erdos1160.SylowCore
import Mathlib.Data.Nat.Choose.Factorization

/-! # The alternating group of degree 37 has no subgroup of order 148 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

theorem false_of_order148_even_image {H Y : Type*} [Group H] [Finite H] [Fintype Y] [DecidableEq Y]
    (hH : Nat.card H = 148) (hY : Fintype.card Y = 37)
    (f : H →* Perm Y) (hf : Function.Injective f) (heven : ∀ g, Perm.sign (f g) = 1) : False := by
  classical
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  let X := Unit ⊕ Y
  let F : H →* Perm X := (Perm.sumCongrHom Unit Y).comp ((1 : H →* Perm Unit).prod f)
  have hF : Function.Injective F := fun _ _ h => hf (congrArg Prod.snd (Perm.sumCongrHom_injective h))
  have hsign (g : H) : Perm.sign (F g) = 1 := by
    change Perm.sign (Perm.sumCongr 1 (f g)) = 1
    simp [Perm.sign_sumCongr, heven]
  let P : Sylow 37 H := default
  obtain ⟨hp, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 4) hH (by decide)
  have hd := P.card_dvd_index
  rw [hi] at hd
  have hm := card_sylow_modEq_one 37 H
  have hr : Nat.card (Sylow 37 H) = 1 :=
    (show ∀ r ∈ (4 : ℕ).divisors, r ≡ 1 [MOD 37] → r = 1 by decide) _
      (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hm
  let : Subsingleton (Sylow 37 H) := Finite.card_le_one_iff_subsingleton.mp hr.le
  have hnormal := P.normal_of_subsingleton
  let C := P.toSubgroup.map F
  let N := normalizer (C : Set (Perm X))
  have hC : Nat.card C = 37 := (card_map_of_injective hF).trans hp
  have hCX : Fintype.card X = 38 := by simp [X, hY]
  have hfac : (38 : ℕ).factorial.factorization 37 = 1 := by
    rw [Nat.factorization_factorial (p := 37) (b := 2) (by decide) (by decide)]
    decide
  have hnx : 1 < Nat.card X := by rw [Nat.card_eq_fintype_card, hCX]; decide
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hnx
  let Q : Sylow 37 (Perm X) := Sylow.ofCard C (by
    rw [Nat.card_perm, Nat.card_eq_fintype_card (α := X), hCX, hfac, pow_one, hC])
  have hQ : Q.toSubgroup ≤ alternatingGroup X := by
    rintro _ ⟨g, _, rfl⟩
    exact Perm.mem_alternatingGroup.mpr (hsign g)
  have htwo := even_normalizer_card_mul_two_dvd_of_sylow Q hQ
  let s := Perm.sign.comp N.subtype
  change Nat.card s.ker * 2 = Nat.card N at htwo
  have hsub : F.range ≤ N := by
    have h := Subgroup.le_normalizer_map F (H := P.toSubgroup)
    rwa [normalizer_eq_top_iff.mpr hnormal, Subgroup.map_top] at h
  have hle : F.range.subgroupOf N ≤ s.ker := by
    intro y hy
    obtain ⟨g, hg⟩ := (show (y : Perm X) ∈ F.range from hy)
    apply MonoidHom.mem_ker.mpr
    change Perm.sign (y : Perm X) = 1
    rw [← hg, hsign]
  have hdiv := card_dvd_of_le hle
  rw [Nat.card_congr (subgroupOfEquivOfLe hsub).toEquiv,
    ← Nat.card_congr (MonoidHom.ofInjective hF).toEquiv, hH] at hdiv
  have h := Nat.mul_dvd_mul hdiv (dvd_refl 2)
  rw [htwo] at h
  exact (by decide : ¬ 148 * 2 ∣ 37 * (37 - 1))
    (h.trans (card_normalizer_prime_perm_succ_dvd (by decide : Nat.Prime 37) hCX C hC))

end Erdos1160

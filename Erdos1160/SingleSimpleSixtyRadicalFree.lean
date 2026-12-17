module

public import Erdos1160.RadicalFreeProductSocleProfile
public import Erdos1160.SolvableRadical
import Erdos1160.SolvableNormalAbelian
import Erdos1160.SylowCore

/-!
# Radical-free groups with one simple factor of order sixty
-/

@[expose] public section

open Finset MulAction

namespace Erdos1160

/-- Automorphisms of a simple group of order sixty act faithfully on its
six Sylow five subgroups. -/
theorem card_mulAut_dvd_720_of_simple_sixty {H : Type*} [Group H] [Finite H] [IsSimpleGroup H]
    (hH : Nat.card H = 60) : Nat.card (MulAut H) ∣ 720 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 H := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 12) hH (by decide)
  have hd : Nat.card (Sylow 5 H) ∣ 12 := hi ▸ P.card_dvd_index
  have htest : ∀ s ∈ (12 : ℕ).divisors, s ≡ 1 [MOD 5] → s = 1 ∨ s = 6 := by decide +kernel
  have hsylow : Nat.card (Sylow 5 H) = 6 := by
    refine (htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 5 H)).resolve_left ?_
    intro hc
    let : Subsingleton (Sylow 5 H) := Finite.card_le_one_iff_subsingleton.mp hc.le
    let : (P : Subgroup H).Normal := P.normal_of_subsingleton
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with h | h
    · rw [h, Subgroup.card_bot] at hP
      contradiction
    · rw [h, Subgroup.card_top, hH] at hP
      contradiction
  let ρ := MulAction.toPermHom H (Sylow 5 H)
  have hρ : Function.Injective ρ := by
    apply (MonoidHom.ker_eq_bot_iff ρ).mp
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker).resolve_right ?_
    intro htop
    have hsub : Subsingleton (Sylow 5 H) := ⟨fun P Q => by
      obtain ⟨x, hx⟩ := exists_smul_eq H P Q
      have hxker : x ∈ ρ.ker := by rw [htop]; exact Subgroup.mem_top x
      have hfix : x • P = P :=
        congrArg (fun e : Equiv.Perm (Sylow 5 H) => e P) (MonoidHom.mem_ker.mp hxker)
      exact hfix.symm.trans hx⟩
    have hsmall := Finite.card_le_one_iff_subsingleton.mpr hsub
    rw [hsylow] at hsmall
    omega
  let ψ := MulAction.toPermHom (MulAut H) (Sylow 5 H)
  have hψ : Function.Injective ψ := by
    apply (MonoidHom.ker_eq_bot_iff ψ).mp
    apply le_antisymm _ bot_le
    intro a ha
    change a = 1
    have hfix (P : Sylow 5 H) : a • P = P :=
      congrArg (fun e : Equiv.Perm (Sylow 5 H) => e P) (MonoidHom.mem_ker.mp ha)
    apply MulEquiv.ext
    intro x
    change a x = x
    apply hρ
    apply Equiv.ext
    intro P
    change a x • P = x • P
    have hcomp : a * MulAut.conj x = MulAut.conj (a x) * a := by
      apply MulEquiv.ext
      intro y
      simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
    calc
      _ = MulAut.conj (a x) • P := rfl
      _ = MulAut.conj (a x) • (a • P) := by rw [hfix]
      _ = a • (MulAut.conj x • P) := by rw [← mul_smul, ← mul_smul, hcomp]
      _ = x • P := hfix _
  have hd := Subgroup.card_dvd_of_injective ψ hψ
  rwa [Nat.card_perm, hsylow] at hd

/-- If every nonsolvable simple divisor has order sixty and the ambient
order is indivisible by the square of sixty, the unique simple socle factor embeds the group in
its degree-six permutation automorphism action. -/
theorem sixty_dvd_and_card_dvd_720_of_sq_not_dvd (G : FiniteGrp.{0}) {n : ℕ}
    (hdiv : Nat.card G ∣ n) (hn : ¬ 60 ^ 2 ∣ n)
    (hsimple : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ Group.IsSolvable H →
      Nat.card H ∣ n → Nat.card H = 60)
    (hrad : solvableRadical G = ⊥) (hnon : 1 < Nat.card G) :
    60 ∣ Nat.card G ∧ Nat.card G ∣ 720 := by
  classical
  have hbot (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ :=
    le_bot_iff.mp (hrad ▸ @le_solvableRadical G _ _ N hn hs)
  obtain ⟨k, s, hz, _, _, hprod, F, hF, _, ⟨e⟩⟩ := exists_nonabelian_simple_socle_profile G hbot
  have horder (i : Fin k) : Nat.card (F i) = 60 := by
    obtain ⟨hc, hi, hna⟩ := hF i
    have hns : ¬ Group.IsSolvable (F i) := by
      intro hs
      let : IsSimpleGroup (F i) := hi
      let : Group.IsSolvable (F i) := hs
      obtain ⟨A, hAn, hAb, hAc⟩ := exists_nontrivial_normal_abelian (G := F i)
      let : A.Normal := hAn
      have ht := (IsSimpleGroup.eq_bot_or_eq_top_of_normal A).resolve_left hAb
      subst A
      apply hna
      exact ⟨⟨fun x y => congrArg Subtype.val (hAc.is_comm.comm (⟨x, trivial⟩ : (⊤ : Subgroup (F i))) ⟨y, trivial⟩)⟩⟩
    exact hsimple _ hi hns (hc ▸ (dvd_prod_of_mem s (mem_univ i)).trans (hprod.trans hdiv))
  have hs (i : Fin k) : s i = 60 := (hF i).1.symm.trans (horder i)
  have hp : 60 ^ k ∣ Nat.card G := by simpa only [hs, prod_const, card_univ, Fintype.card_fin] using hprod
  have hk : k = 1 := by
    have hk0 : k ≠ 0 := fun he => (by omega : Nat.card G ≠ 1) (hz.mp he)
    by_contra h
    have h2 : 60 ^ 2 ∣ n := (pow_dvd_pow 60 (show 2 ≤ k by omega)).trans (hp.trans hdiv)
    exact hn h2
  subst k
  have eS : socle G ≃* F 0 := e.trans (MulEquiv.piUnique _)
  let f := (MulAut.congr eS).toMonoidHom.comp (MulAut.conjNormal (H := socle G))
  have hf := (MulAut.congr eS).injective.comp (socle_conjugation_injective_of_radical_free hbot)
  let : IsSimpleGroup (F 0) := (hF 0).2.1
  exact ⟨by simpa only [pow_one] using hp,
    (Subgroup.card_dvd_of_injective f hf).trans (card_mulAut_dvd_720_of_simple_sixty (horder 0))⟩

/-- An ambient order below 3600 excludes a second simple socle factor of order sixty. -/
theorem sixty_dvd_and_card_dvd_720_of_simple_divisors (G : FiniteGrp.{0}) {n : ℕ}
    (hdiv : Nat.card G ∣ n) (hnpos : 0 < n) (hn : n < 3600)
    (hsimple : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ Group.IsSolvable H →
      Nat.card H ∣ n → Nat.card H = 60)
    (hrad : solvableRadical G = ⊥) (hnon : 1 < Nat.card G) :
    60 ∣ Nat.card G ∧ Nat.card G ∣ 720 := by
  apply sixty_dvd_and_card_dvd_720_of_sq_not_dvd G hdiv _ hsimple hrad hnon
  intro hd
  exact (by omega : ¬ 3600 ≤ n) (Nat.le_of_dvd hnpos hd)

end Erdos1160

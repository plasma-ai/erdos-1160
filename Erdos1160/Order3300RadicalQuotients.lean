module

public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import Erdos1160.Order3300SimpleDivisors
import Erdos1160.SingleSimpleSixtyRadicalFree
import Erdos1160.SolvableNormalAbelian
import Erdos1160.Order660Sylow
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability

/-!
# Radical quotients of nonsolvable groups of order 3300
-/

@[expose] public section

open Finset MulAction

namespace Erdos1160

private theorem mulAut_sylow_action_injective {H : Type*} [Group H] {p : ℕ}
    (hρ : Function.Injective (MulAction.toPermHom H (Sylow p H))) :
    Function.Injective (MulAction.toPermHom (MulAut H) (Sylow p H)) := by
  let ψ := MulAction.toPermHom (MulAut H) (Sylow p H)
  apply (MonoidHom.ker_eq_bot_iff ψ).mp
  apply le_antisymm _ bot_le
  intro a ha
  change a = 1
  have hfix (P : Sylow p H) : a • P = P :=
    congrArg (fun e : Equiv.Perm (Sylow p H) => e P) (MonoidHom.mem_ker.mp ha)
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

private theorem radical_free_dvd_3300 (G : FiniteGrp.{0}) (hdiv : Nat.card G ∣ 3300)
    (hrad : solvableRadical G = ⊥) (hnon : 1 < Nat.card G) : Nat.card G = 60 ∨ Nat.card G = 660 := by
  classical
  have hbot (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ :=
    le_bot_iff.mp (hrad ▸ @le_solvableRadical G _ _ N hn hs)
  obtain ⟨k, s, hz, _, _, hprod, F, hF, _, ⟨e⟩⟩ := exists_nonabelian_simple_socle_profile G hbot
  have horder (i : Fin k) : Nat.card (F i) = 60 ∨ Nat.card (F i) = 660 := by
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
    exact @card_cases_of_simple_dvd_3300 (F i) hi hns
      (hc ▸ (dvd_prod_of_mem s (mem_univ i)).trans (hprod.trans hdiv))
  have hs (i : Fin k) : 60 ∣ s i := by
    rw [← (hF i).1]
    rcases horder i with h | h
    · rw [h]
    · rw [h]
      decide
  have hp : 60 ^ k ∣ Nat.card G := by
    have h := prod_dvd_prod_of_dvd (s := univ) (fun _ : Fin k => 60) s (fun i _ => hs i)
    simpa only [prod_const, card_univ, Fintype.card_fin] using h.trans hprod
  have hk : k = 1 := by
    have hk0 : k ≠ 0 := fun he => (by omega : Nat.card G ≠ 1) (hz.mp he)
    by_contra h
    have h2 : 60 ^ 2 ∣ 3300 := (pow_dvd_pow 60 (show 2 ≤ k by omega)).trans (hp.trans hdiv)
    exact (by decide : ¬ 60 ^ 2 ∣ 3300) h2
  subst k
  have eS : socle G ≃* F 0 := e.trans (MulEquiv.piUnique _)
  let f := (MulAut.congr eS).toMonoidHom.comp (MulAut.conjNormal (H := socle G))
  have hf := (MulAut.congr eS).injective.comp (socle_conjugation_injective_of_radical_free hbot)
  let : IsSimpleGroup (F 0) := (hF 0).2.1
  have hfactor : Nat.card (F 0) ∣ Nat.card G :=
    (hF 0).1 ▸ (dvd_prod_of_mem s (mem_univ 0)).trans hprod
  rcases horder 0 with h60 | h660
  · have hd := (Subgroup.card_dvd_of_injective f hf).trans (card_mulAut_dvd_720_of_simple_sixty h60)
    have hsmall : Nat.card G ∣ 60 := Nat.dvd_gcd hdiv hd
    exact Or.inl (Nat.dvd_antisymm hsmall (h60 ▸ hfactor))
  · have htest : ∀ d ∈ (3300 : ℕ).divisors, 660 ∣ d → d = 660 ∨ d = 3300 := by decide +kernel
    refine Or.inr ((htest _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) (h660 ▸ hfactor)).resolve_right ?_)
    intro hG
    have hn : ¬ HasNormalPrime 11 (F 0) := fun h =>
      false_of_proper_normal_size h (by decide) (by rw [h660]; decide)
    obtain ⟨h12, hρ⟩ := order660_sylow_eleven_faithful (F 0) h660 hn
    let X := Sylow 11 (F 0)
    let : Fintype X := Fintype.ofFinite X
    let ψ := MulAction.toPermHom (MulAut (F 0)) X
    exact not_injective_perm_twelve_of_card_3300 hG (Nat.card_eq_fintype_card.symm.trans h12)
      (ψ.comp f) ((mulAut_sylow_action_injective hρ).comp hf)

/-- The radical quotient of a nonsolvable group of order 3300 has order 60 or 660. -/
theorem order3300_radical_quotient_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 3300)
    (hns : ¬ Group.IsSolvable G) :
    HasSolvableRadicalQuotientOrder 60 G ∨ HasSolvableRadicalQuotientOrder 660 G := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hd : Nat.card Q ∣ 3300 := hG ▸ R.card_quotient_dvd_card
  have hpos : 1 < Nat.card Q := by
    by_contra! hh
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
    exact hns (Group.isSolvable_of_subgroup_quotient R)
  have hbot : solvableRadical Q = ⊥ :=
    quotient_solvableRadical_no_solvable_normal_subgroup G _
      (solvableRadical_normal (G ⧸ solvableRadical G))
      (solvableRadical_isSolvable (G ⧸ solvableRadical G))
  exact radical_free_dvd_3300 Q hd hbot hpos

end Erdos1160

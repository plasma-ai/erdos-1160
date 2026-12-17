module

public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import Erdos1160.Order3960SimpleDivisors
import all Erdos1160.Order3300RadicalQuotients
import all Erdos1160.Order2700NonsolvableCount
import Erdos1160.OrderThreeHundredSixtySimpleSylow
import Erdos1160.Order1320Sylow
import Erdos1160.Order1980Simple
import Erdos1160.Order1980SylowEleven
import Erdos1160.SingleSimpleSixtyRadicalFree
import Erdos1160.SolvableNormalAbelian
import Erdos1160.Order660Sylow
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability

/-!
# Radical quotients of nonsolvable groups of order 3960
-/

@[expose] public section

open Finset MulAction

namespace Erdos1160

private theorem injective_sylow_action_of_simple {H : Type*} [Group H] [Finite H]
    [IsSimpleGroup H] {p : ℕ} [Fact p.Prime] (hc : 1 < Nat.card (Sylow p H)) :
    Function.Injective (MulAction.toPermHom H (Sylow p H)) := by
  let ρ := MulAction.toPermHom H (Sylow p H)
  apply (MonoidHom.ker_eq_bot_iff ρ).mp
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker).resolve_right ?_
  intro htop
  have hsub : Subsingleton (Sylow p H) := ⟨fun P Q => by
    obtain ⟨x, hx⟩ := exists_smul_eq H P Q
    have hxker : x ∈ ρ.ker := by rw [htop]; exact Subgroup.mem_top x
    have hfix : x • P = P :=
      congrArg (fun e : Equiv.Perm (Sylow p H) => e P) (MonoidHom.mem_ker.mp hxker)
    exact hfix.symm.trans hx⟩
  exact (not_le_of_gt hc) (Finite.card_le_one_iff_subsingleton.mpr hsub)

/-- The radical-free divisor orders are five smaller terminal orders or a simple group of order 3960. -/
theorem order3960_radical_free_cases (G : FiniteGrp.{0}) (hdiv : Nat.card G ∣ 3960)
    (hrad : solvableRadical G = ⊥) (hnon : 1 < Nat.card G) :
    Nat.card G ∈ ({60, 120, 360, 660, 1320} : Finset ℕ) ∨
      (Nat.card G = 3960 ∧ IsSimpleGroup G) := by
  classical
  have hbot (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ :=
    le_bot_iff.mp (hrad ▸ @le_solvableRadical G _ _ N hn hs)
  obtain ⟨k, s, hz, _, _, hprod, F, hF, _, ⟨e⟩⟩ := exists_nonabelian_simple_socle_profile G hbot
  have horder (i : Fin k) : Nat.card (F i) ∈ ({60, 360, 660, 1320, 3960} : Finset ℕ) := by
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
    exact @card_cases_of_simple_dvd_3960 (F i) hi hns
      (hc ▸ (dvd_prod_of_mem s (mem_univ i)).trans (hprod.trans hdiv))
  have hs (i : Fin k) : 60 ∣ s i := by
    rw [← (hF i).1]
    have hh := horder i
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with h | h | h | h | h
    all_goals exact h.symm ▸ (by decide)
  have hp : 60 ^ k ∣ Nat.card G := by
    have h := prod_dvd_prod_of_dvd (s := univ) (fun _ : Fin k => 60) s (fun i _ => hs i)
    simpa only [prod_const, card_univ, Fintype.card_fin] using h.trans hprod
  have hk : k = 1 := by
    have hk0 : k ≠ 0 := fun he => (by omega : Nat.card G ≠ 1) (hz.mp he)
    by_contra h
    have h2 : 60 ^ 2 ∣ 3960 := (pow_dvd_pow 60 (show 2 ≤ k by omega)).trans (hp.trans hdiv)
    exact (by decide : ¬ 60 ^ 2 ∣ 3960) h2
  subst k
  have eS : socle G ≃* F 0 := e.trans (MulEquiv.piUnique _)
  let f := (MulAut.congr eS).toMonoidHom.comp (MulAut.conjNormal (H := socle G))
  have hf := (MulAut.congr eS).injective.comp (socle_conjugation_injective_of_radical_free hbot)
  let : IsSimpleGroup (F 0) := (hF 0).2.1
  have htest : ∀ n ∈ (3960 : ℕ).divisors, 60 ∣ n →
      n ∈ ({60, 120, 360, 660, 1320} : Finset ℕ) ∨ n = 180 ∨ n = 1980 ∨ n = 3960 := by
    decide +kernel
  rcases htest _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) (by simpa using hp) with h | h | h | hG
  · exact Or.inl h
  · exact (radical_ne_bot_of_card_180 G h hrad).elim
  · let : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact (order1980_not_simple h (order1980_radical_free_isSimpleGroup h hbot)).elim
  right
  refine ⟨hG, ?_⟩
  have h12 {p : ℕ} (hc : Nat.card (Sylow p (F 0)) = 12)
      (hρ : Function.Injective (MulAction.toPermHom (F 0) (Sylow p (F 0)))) : False := by
    let X := Sylow p (F 0)
    let : Fintype X := Fintype.ofFinite X
    let ψ := MulAction.toPermHom (MulAut (F 0)) X
    exact not_injective_perm_twelve_of_card_3960 hG (Nat.card_eq_fintype_card.symm.trans hc)
      (ψ.comp f) ((mulAut_sylow_action_injective hρ).comp hf)
  have hh := horder 0
  simp only [mem_insert, mem_singleton] at hh
  rcases hh with h60 | h360 | h660 | h1320 | h3960
  · have hd := (Subgroup.card_dvd_of_injective f hf).trans (card_mulAut_dvd_720_of_simple_sixty h60)
    exact ((by decide : ¬ 3960 ∣ 720) (hG ▸ hd)).elim
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hc := order_three_hundred_sixty_simple_card_sylow_three h360
    let X := Sylow 3 (F 0)
    let ψ := MulAction.toPermHom (MulAut (F 0)) X
    have hρ := injective_sylow_action_of_simple (show 1 < Nat.card X by rw [show Nat.card X = 10 from hc]; decide)
    have hd := Subgroup.card_dvd_of_injective (ψ.comp f) ((mulAut_sylow_action_injective hρ).comp hf)
    rw [Nat.card_perm, show Nat.card X = 10 from hc, hG] at hd
    exact ((by decide : ¬ 3960 ∣ Nat.factorial 10) hd).elim
  · have hn : ¬ HasNormalPrime 11 (F 0) := fun h =>
      false_of_proper_normal_size h (by decide) (by rw [h660]; decide)
    obtain ⟨hc, hρ⟩ := order660_sylow_eleven_faithful (F 0) h660 hn
    exact (h12 hc hρ).elim
  · rcases order1320_sylow_eleven_cover (F 0) h1320 with h | h | h | h
    · exact (false_of_proper_normal_size h (by decide) (by rw [h1320]; decide)).elim
    · exact (false_of_proper_normal_size h (by decide) (by rw [h1320]; decide)).elim
    · exact (false_of_proper_normal_size h (by decide) (by rw [h1320]; decide)).elim
    · exact (h12 h.1 h.2).elim
  · have htop := (socle G).eq_top_of_card_eq ((Nat.card_congr eS.toEquiv).trans (h3960.trans hG.symm))
    exact (((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).symm.trans eS).isSimpleGroup

end Erdos1160

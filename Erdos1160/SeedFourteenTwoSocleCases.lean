module

public import Erdos1160.SocleProfileCount
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.Order7200TwoSimpleFactors
import all Erdos1160.Order1680RadicalFree
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

public section

open Finset Subgroup
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private theorem small_simple_orders (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (hna : ¬ IsMulCommutative H) (h : Nat.card H ≤ 273) :
    Nat.card H = 60 ∨ Nat.card H = 168 := by
  have hc : ∀ m ∈ range 274, m = 60 ∨ m = 168 ∨ extraExcluded m := by decide +kernel
  exact (hc _ (mem_range.mpr (by omega))).imp_right fun hm =>
    hm.resolve_right (extraExcluded_false H fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩)

abbrev TwoAlternatingFive := Fin 2 → alternatingGroup (Fin 5)

def MixedSocle (G : FiniteGrp.{0}) : Prop :=
  ∃ s : Fin 2 → ℕ, (s 0 = 60 ∧ s 1 = 168 ∨ s 0 = 168 ∧ s 1 = 60) ∧
    HasProductSocleProfile (fun F => IsSimpleGroup F ∧ ¬ IsMulCommutative F) s G

theorem radical_free_socle_cases_to_16384 (G : FiniteGrp.{0}) (hr : solvableRadical G = ⊥)
    (hn : Nat.card G ≠ 1) (hle : Nat.card G ≤ 16384) :
    IsSimpleGroup (socle G) ∨ HasRadicalFreeSocleType TwoAlternatingFive G ∨
    Nat.card G = 10080 ∧ MixedSocle G := by
  classical
  have hbot := order1680_no_solvable_normal_subgroup hr
  obtain ⟨k,s,hz,_,_,hp,F,hF,_,⟨e⟩⟩ := exists_nonabelian_simple_socle_profile G hbot
  let : ∀ i, IsSimpleGroup (F i) := fun i => (hF i).2.1
  have hmin (i : Fin k) : 60 ≤ s i := by
    by_contra! h
    have hc := (hF i).1
    rcases small_simple_orders (F i) (hF i).2.2 (by omega) with h | h <;> omega
  have hbound : (∏ i, s i) ≤ 16384 := (Nat.le_of_dvd Nat.card_pos hp).trans hle
  have hk : k = 1 ∨ k = 2 := by
    have h0 : k ≠ 0 := fun he => hn (hz.mp he)
    have h := prod_le_prod (s := univ) (fun i _ => hmin i)
    simp only [prod_const,card_univ,Fintype.card_fin] at h
    by_contra! hh
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 60) (by omega : 3 ≤ k)
    omega
  rcases hk with rfl | rfl
  · exact Or.inl (e.trans (MulEquiv.piUnique _)).isSimpleGroup
  · rw [Fin.prod_univ_two] at hbound hp
    have h0 := hmin 0
    have h1 := hmin 1
    have hs (i : Fin 2) : s i = 60 ∨ s i = 168 := by
      rw [← (hF i).1]
      apply small_simple_orders _ (hF i).2.2
      rw [(hF i).1]
      fin_cases i
      · have h := Nat.mul_le_mul_left (s 0) h1
        change s 0 ≤ 273
        omega
      · have h := Nat.mul_le_mul_right (s 1) h0
        change s 1 ≤ 273
        omega
    have hm (hh : s 0 = 60 ∧ s 1 = 168 ∨ s 0 = 168 ∧ s 1 = 60) :
        Nat.card G = 10080 ∧ MixedSocle G := by
      refine ⟨?_,s,hh,F,hF,hbot,⟨e⟩⟩
      rcases hh with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb] at hp <;> obtain ⟨a,ha⟩ := hp <;>
        have := Nat.card_pos (α := G) <;> omega
    rcases hs 0 with ha | ha <;> rcases hs 1 with hb | hb
    · have hf (i : Fin 2) : Nat.card (F i) = 60 := by
        rw [(hF i).1]
        fin_cases i
        · exact ha
        · exact hb
      exact Or.inr (Or.inl ⟨hbot,⟨e.trans (MulEquiv.piCongrRight fun i =>
        (mulEquiv_alternating_five_of_simple_sixty (hf i)).some)⟩⟩)
    · exact Or.inr (Or.inr (hm (Or.inl ⟨ha,hb⟩)))
    · exact Or.inr (Or.inr (hm (Or.inr ⟨ha,hb⟩)))
    · rw [ha,hb] at hbound
      contradiction

end Erdos1160.SeedFourteen

module

public import Erdos1160.Order20160Five

/-! # Normalizers of Sylow two-subgroups at order 20160 -/

@[expose] public section

open Subgroup MulAction Erdos1160.CharacterRows

namespace Erdos1160.Order20160

set_option maxHeartbeats 3600000

theorem two_count (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) :
    Nat.card (Sylow 2 G) = 105 ∨ Nat.card (Sylow 2 G) = 315 := by
  classical
  rcases two_counts G hG h with hr | hr
  · exfalso
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let : Fintype G := Fintype.ofFinite G
    have hns := not_solvable hG
    let P : Sylow 2 G := default
    let K := P.toSubgroup
    let N := normalizer (K : Set G)
    have hk : Nat.card K = 64 := by
      change Nat.card P = 64
      rw [P.card_eq_multiplicity, hG]
      decide +kernel
    have hn : Nat.card N = 320 := by
      have he := N.card_mul_index
      rw [show N.index = 63 from P.card_eq_index_normalizer.symm.trans hr, hG] at he
      omega
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 5 (by rw [hn]; decide)
    let D := zpowers (x : G)
    have hD : Nat.card D = 5 := (Nat.card_zpowers _).trans ((orderOf_coe x).trans hx)
    let Q : Sylow 5 G := Sylow.ofCard D (by rw [hD, hG]; decide +kernel)
    have hd : D ≤ normalizer (K : Set G) := zpowers_le.mpr x.property
    let := MulDistribMulAction.compHom K (K.normalizerMonoidHom.comp (Subgroup.inclusion hd))
    let F : Subgroup K :=
      { carrier := fixedPoints D K
        one_mem' := fun g => smul_one g
        mul_mem' := fun {y z} hy hz g => by rw [smul_mul', hy g, hz g]
        inv_mem' := fun {y} hy g => by rw [smul_inv', hy g] }
    have hm : Nat.card K ≡ Nat.card F [MOD 5] :=
      (show IsPGroup 5 D from Q.isPGroup').card_modEq_card_fixedPoints K
    have hf := F.card_subgroup_dvd_card
    rw [hk] at hm hf
    have ht : ∀ d ∈ (64 : ℕ).divisors, 64 ≡ d [MOD 5] → 4 ∣ d := by decide +kernel
    have h4 := ht _ (Nat.mem_divisors.mpr ⟨hf, by decide⟩) hm
    have hle : F.map K.subtype ≤ centralizer (Q : Set G) := by
      rintro _ ⟨y, hy, rfl⟩
      apply mem_centralizer_iff.mpr
      intro g hg
      have he : (⟨g, hg⟩ : D) • y = y := hy _
      have he' : g * y.val * g⁻¹ = y.val := congrArg Subtype.val he
      exact mul_inv_eq_iff_eq_mul.mp he'
    have h4' := card_dvd_of_le hle
    rw [card_map_of_injective K.subtype_injective] at h4'
    have hC := h4.trans h4'
    obtain ⟨t, c, ht, ht', hsize, hc, _⟩ := prime_character_constraints hns Q hD
    have htest : ∀ t ∈ (4 : ℕ).divisors, 1 < t → t = 2 ∨ t = 4 := by decide
    have he := (normalizer (Q : Set G)).card_mul_index
    rw [← Q.card_eq_index_normalizer, hsize, hG] at he
    rcases htest _ (Nat.mem_divisors.mpr ⟨ht', by decide⟩) ht with rfl | rfl <;>
      rcases five_count G hG h with hq | hq <;> rw [hq] at he <;> omega
  · exact hr

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.two_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.two_count

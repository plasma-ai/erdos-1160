module

public import Erdos1160.Order7920Sylows

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order7920

theorem fixedPoints_card_dvd_normalizer {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [IsPretransitive G X] [Finite X] {p : ℕ} [Fact p.Prime]
    (Q : Sylow p G) (x : X) (hx : x ∈ fixedPoints Q X) :
    Nat.card (fixedPoints Q X) ∣ Nat.card (normalizer (Q : Set G)) := by
  classical
  let N := normalizer (Q : Set G)
  have hset : orbit N x = fixedPoints Q X := by
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      apply mem_fixedPoints.mpr
      intro q
      have hm : (v : G)⁻¹ * (q : G) * (v : G) ∈ Q := by
        have hh := (Subgroup.mem_normalizer_iff.mp (N.inv_mem v.property) _).mp q.property
        rw [inv_inv] at hh
        exact hh
      have hh := mem_fixedPoints.mp hx (⟨_,hm⟩ : Q)
      change ((v : G)⁻¹ * (q : G) * (v : G)) • x = x at hh
      change (q : G) • ((v : G) • x) = (v : G) • x
      simpa only [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul] using congrArg (fun z => (v : G) • z) hh
    · intro hy
      obtain ⟨g,hg⟩ := exists_smul_eq G x y
      have hQx : Q.toSubgroup ≤ stabilizer G x := fun q hq => mem_fixedPoints.mp hx ⟨q,hq⟩
      have hQy : Q.toSubgroup ≤ stabilizer G y := fun q hq => mem_fixedPoints.mp hy ⟨q,hq⟩
      have hQg : (g • Q).toSubgroup ≤ stabilizer G y := by
        rw [← hg, stabilizer_smul_eq_stabilizer_map_conj]
        exact Subgroup.map_mono hQx
      obtain ⟨v,hv⟩ := exists_smul_eq (stabilizer G y) ((g • Q).subtype hQg) (Q.subtype hQy)
      simp_rw [Sylow.smul_subtype, Subgroup.smul_def, smul_smul] at hv
      refine ⟨⟨v * g, Sylow.smul_eq_iff_mem_normalizer.mp (Sylow.subtype_injective hv)⟩, ?_⟩
      change ((v : G) * g) • x = y
      rw [mul_smul,hg]
      exact v.property
  rw [← hset, Nat.card_congr (orbitEquivQuotientStabilizer N x)]
  exact (stabilizer N x).index_dvd_card

theorem normalizer_five_card {G : FiniteGrp.{0}} [IsSimpleGroup G] (hg : Nat.card G = 7920)
    (Q : Sylow 5 G) : Nat.card (normalizer (Q : Set G)) = 120 ∨ Nat.card (normalizer (Q : Set G)) = 20 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := (normalizer (Q : Set G)).card_mul_index
  rw [← Q.card_eq_index_normalizer,hg] at h
  rcases (five G hg Q).2.1 with hh | hh <;> rw [hh] at h <;> omega

end Erdos1160.Order7920

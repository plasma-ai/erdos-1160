module

public import Erdos1160.FrattiniActionConjugacy

@[expose] public section

open scoped Pointwise
open MulAction

namespace Erdos1160

variable {N : Type*} [Group N] [Finite N]

local instance : Finite (MulAut N) :=
  Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective

private theorem eq_or_eq_inv_of_order_three_of_mem_zpowers {G : Type*} [Group G] [Finite G]
    {x y : G} (hx : orderOf x = 3) (hy : y ≠ 1) (h : y ∈ Subgroup.zpowers x) :
    y = x ∨ y = x⁻¹ := by
  classical
  rw [mem_zpowers_iff_mem_range_orderOf, hx, Finset.mem_image] at h
  obtain ⟨i, hi, hiy⟩ := h
  have hi' := Finset.mem_range.mp hi
  have hx₂ : x ^ 2 = x⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show 2 + 1 = 3 by decide, ← hx, pow_orderOf_eq_one]
  obtain h₀ | h₁ | h₂ : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact False.elim (hy (by simpa [h₀] using hiy.symm))
  · exact Or.inl (by simpa [h₁] using hiy.symm)
  · exact Or.inr (by simpa [h₂, hx₂] using hiy.symm)

/-- Conjugation and inversion reduce order-three automorphisms to representatives
indexed by order-three subgroups of one Sylow subgroup of the Frattini image. -/
theorem exists_frattini_rotation_representatives [Fact (Nat.Prime 3)]
    (hN : IsPGroup 2 N) (S : Sylow 3 (frattiniQuotientMulAut N).range) :
    ∃ I : Set {X : Subgroup S // Nat.card X = 3},
      ∃ rep : I → {σ : MulAut N // orderOf σ = 3},
        ∀ σ : MulAut N, orderOf σ = 3 →
          ∃ i : I, ∃ a : MulAut N,
            MulAut.conj a σ = (rep i).val ∨ MulAut.conj a σ = (rep i).val⁻¹ := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A := (frattiniQuotientMulAut N).range
  let f : MulAut N →* A := (frattiniQuotientMulAut N).rangeRestrict
  let : Finite (MulAut (N ⧸ frattini N)) := Finite.of_injective
    (fun e : MulAut (N ⧸ frattini N) => (e : N ⧸ frattini N → N ⧸ frattini N))
    DFunLike.coe_injective
  have hf : Function.Surjective f := (frattiniQuotientMulAut N).rangeRestrict_surjective
  have hker : ¬ 3 ∣ Nat.card f.ker := by
    rw [show f.ker = (frattiniQuotientMulAut N).ker from MonoidHom.ker_rangeRestrict _]
    obtain ⟨n, hn⟩ := (isPGroup_ker_frattiniQuotientMulAut N hN).exists_card_eq
    rw [hn]
    exact fun h => (by decide : ¬ 3 ∣ (2 : ℕ)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  let I : Set {X : Subgroup S // Nat.card X = 3} :=
    {i | ∃ r : {σ : MulAut N // orderOf σ = 3},
      (Subgroup.zpowers r.val).map f = i.val.map S.toSubgroup.subtype}
  let rep (i : I) : {σ : MulAut N // orderOf σ = 3} := i.property.choose
  refine ⟨I, rep, fun σ hσ => ?_⟩
  let R := Subgroup.zpowers σ
  have hR : Nat.card R = 3 := by rw [Nat.card_zpowers, hσ]
  have hRmap : Nat.card (R.map f) = 3 := by
    have hd := Subgroup.card_range_dvd (f.comp R.subtype)
    rw [MonoidHom.range_comp, R.range_subtype, hR] at hd
    obtain hd | hd := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd
    · have hle : R ≤ f.ker := (Subgroup.map_eq_bot_iff R).mp (Subgroup.card_eq_one.mp hd)
      exact False.elim (hker (hR ▸ Subgroup.card_dvd_of_le hle))
    · exact hd
  have hpg : IsPGroup 3 (R.map f) := IsPGroup.of_card (n := 1) (by simpa using hRmap)
  obtain ⟨T, hT⟩ := hpg.exists_le_sylow
  obtain ⟨b, hb⟩ := exists_smul_eq A T S
  let B := (R.map f).map (MulAut.conj b).toMonoidHom
  have hBS : B ≤ S := by
    have h : (T.toSubgroup.map (MulAut.conj b).toMonoidHom : Subgroup A) = S.toSubgroup :=
      congrArg (fun U : Sylow 3 A => U.toSubgroup) hb
    exact (Subgroup.map_mono hT).trans_eq h
  let X := B.subgroupOf S.toSubgroup
  have hX : Nat.card X = 3 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBS).toEquiv,
      Subgroup.card_map_of_injective (MulAut.conj b).injective, hRmap]
  have hXmap : X.map S.toSubgroup.subtype = B := Subgroup.map_subgroupOf_eq_of_le hBS
  obtain ⟨a, ha⟩ := hf b
  let τ := MulAut.conj a σ
  have hτ : orderOf τ = 3 := ((MulAut.conj a).orderOf_eq σ).trans hσ
  have hτmap : (Subgroup.zpowers τ).map f = B := by
    rw [MonoidHom.map_zpowers, show B = (R.map f).map (MulAut.conj b).toMonoidHom from rfl,
      show R = Subgroup.zpowers σ from rfl, MonoidHom.map_zpowers, MonoidHom.map_zpowers]
    congr 1
    simp [τ, MulAut.conj_apply, ha]
  let i : I := ⟨⟨X, hX⟩, ⟨⟨τ, hτ⟩, hτmap.trans hXmap.symm⟩⟩
  have hrep : (Subgroup.zpowers (rep i).val).map f = B :=
    i.property.choose_spec.trans hXmap
  have hRrep : Nat.card (Subgroup.zpowers (rep i).val) = 3 := by
    rw [Nat.card_zpowers, (rep i).property]
  have hbmap : (R.map f).map (MulAut.conj b).toMonoidHom =
      (Subgroup.zpowers (rep i).val).map f := hrep.symm
  obtain ⟨c, hc⟩ := (conjugate_prime_subgroups_iff_map f hker R _ hR hRrep).mpr
    ⟨⟨b, a, ha⟩, hbmap⟩
  have hmem : MulAut.conj c σ ∈ Subgroup.zpowers (rep i).val := by
    rw [← hc, show R = Subgroup.zpowers σ from rfl, MonoidHom.map_zpowers]
    exact Subgroup.mem_zpowers _
  have hne : MulAut.conj c σ ≠ 1 := by
    intro h
    have he : σ = 1 := (MulAut.conj c).injective (h.trans (map_one _).symm)
    rw [he, orderOf_one] at hσ
    omega
  exact ⟨i, c, eq_or_eq_inv_of_order_three_of_mem_zpowers (rep i).property hne hmem⟩

end Erdos1160

/-- info: 'Erdos1160.exists_frattini_rotation_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_frattini_rotation_representatives

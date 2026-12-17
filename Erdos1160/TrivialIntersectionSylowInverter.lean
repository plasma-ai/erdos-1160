module

public import Erdos1160.Order3648Cosets
import all Erdos1160.Order1040SylowFixedPoints
import Erdos1160.PrimeInvertingOrbitFixedPoints

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

/-- In a trivial-intersection Sylow action every orbit other than the marked point is free. -/
theorem sylow_card_eq_one_add_mul_orbits_of_ti {G : Type*} [Group G] [Finite G]
    {q : ℕ} [Fact q.Prime] (S : Sylow q G)
    (hti : ∀ Q : Sylow q G, Q ≠ S → S.toSubgroup ⊓ Q.toSubgroup = ⊥) :
    Nat.card (Sylow q G) = 1 + Nat.card S * (Nat.card (orbitRel.Quotient S (Sylow q G)) - 1) := by
  classical
  let P := S.toSubgroup
  let X := Sylow q G
  let p := Nat.card S
  have hfix : Nat.card (fixedPoints P X) = 1 := card_fixedPoints_sylow_self S
  let Ω := orbitRel.Quotient P X
  let : Fintype Ω := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  let (o : Ω) : Fintype (orbit P o.out) := Fintype.ofFinite _
  obtain ⟨x₀, hx₀⟩ := Nat.card_eq_one_iff_exists.mp hfix
  let o₀ : Ω := Quotient.mk'' (x₀ : X)
  let size (o : Ω) := Nat.card (orbit P o.out)
  have hsingle (o : Ω) : size o = 1 ↔ o = o₀ := by
    rw [show size o = Nat.card (orbit P o.out) from rfl, Nat.card_eq_fintype_card,
      ← mem_fixedPoints_iff_card_orbit_eq_one]
    constructor
    · intro ho
      have h := congrArg Subtype.val (hx₀ ⟨o.out, ho⟩)
      exact (Quotient.out_eq' o).symm.trans (congrArg Quotient.mk'' h)
    · rintro rfl
      have hm : o₀.out ∈ orbit P (x₀ : X) := Quotient.exact'
        (show (Quotient.mk'' o₀.out : Ω) = Quotient.mk'' (x₀ : X) from Quotient.out_eq' o₀)
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp hm
      rw [← hg, (mem_fixedPoints.mp x₀.property) g]
      exact x₀.property
  have hsize (o : Ω) (ho : o ≠ o₀) : size o = p := by
    have hne : o.out ≠ S := by
      intro he
      apply ho
      apply (hsingle o).mp
      rw [show size o = Nat.card (orbit P o.out) from rfl, Nat.card_eq_fintype_card,
        ← mem_fixedPoints_iff_card_orbit_eq_one, he]
      exact S.isPGroup'.sylow_mem_fixedPoints_iff.mpr le_rfl
    have hb : stabilizer P o.out = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro z hz
      have hmem : (z : G) ∈ S.toSubgroup ⊓ normalizer (o.out : Set G) :=
        ⟨z.property, Sylow.smul_eq_iff_mem_normalizer.mp (show (z : G) • o.out = o.out from hz)⟩
      rw [S.isPGroup'.inf_normalizer_sylow o.out, hti o.out hne] at hmem
      exact Subtype.ext (Subgroup.mem_bot.mp hmem)
    change Nat.card (orbit P o.out) = p
    rw [Nat.card_congr (orbitEquivQuotientStabilizer P o.out), ← index_eq_card, hb, index_bot]
  have hsum : Nat.card X = ∑ o : Ω, size o := by
    rw [Nat.card_congr (selfEquivSigmaOrbits P X), Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun o _ => (Nat.card_eq_fintype_card (α := orbit P o.out)).symm)
  have htail : ∑ o ∈ Finset.univ.erase o₀, size o = p * (Fintype.card Ω - 1) := by
    calc
      ∑ o ∈ Finset.univ.erase o₀, size o = ∑ _o ∈ Finset.univ.erase o₀, p :=
        Finset.sum_congr rfl (fun o ho => hsize o (Finset.mem_erase.mp ho).1)
      _ = p * (Fintype.card Ω - 1) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ o₀), Nat.mul_comm]
  rw [hsum, ← Finset.sum_erase_add Finset.univ size (Finset.mem_univ o₀), htail,
    (hsingle o₀).mpr rfl, Nat.card_eq_fintype_card (α := Ω)]
  exact Nat.add_comm _ _

/-- An involution inverting a trivial-intersection Sylow subgroup fixes at most one point per orbit. -/
theorem sylow_inverter_fixed_points_le_orbits {G : Type*} [Group G] [Finite G]
    {q : ℕ} [Fact q.Prime] (S : Sylow q G) (hodd : Odd (Nat.card S))
    {t : G} (ht : InvertsSubgroup t S) :
    Nat.card (fixedBy (Sylow q G) t) ≤ Nat.card (orbitRel.Quotient S (Sylow q G)) := by
  apply card_fixedPoints_le_orbitQuotient_of_inverts (P := (S : Subgroup G)) hodd (t • ·)
  intro a U
  change t • ((a : G) • U) = ((a : G)⁻¹) • (t • U)
  rw [← mul_smul, ← mul_smul, mul_inv_eq_iff_eq_mul.mp (ht a a.property)]

end Erdos1160

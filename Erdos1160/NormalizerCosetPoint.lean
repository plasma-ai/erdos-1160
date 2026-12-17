module

public import Erdos1160.SylowCore
import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

/-- A Sylow subgroup fixes only the base point in the coset action of an overgroup of its normalizer. -/
theorem eq_base_of_sylow_le_coset_stabilizer {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (H : Subgroup G) (hNH : normalizer (P : Set G) ≤ H)
    (x : G ⧸ H) (hx : P.toSubgroup ≤ stabilizer G x) : x = ((1 : G) : G ⧸ H) := by
  let o : G ⧸ H := (1 : G)
  obtain ⟨g, rfl⟩ := exists_smul_eq G o x
  have hPH : P.toSubgroup ≤ H := P.le_normalizer.trans hNH
  have hQH : (g⁻¹ • P).toSubgroup ≤ H := by
    rintro _ ⟨y,hy,rfl⟩
    have hh : y • (g • o) = g • o := hx hy
    apply (show stabilizer G o = H from stabilizer_quotient H).le
    change (g⁻¹ * y * (g⁻¹)⁻¹) • o = o
    simp only [inv_inv,mul_smul,hh,inv_smul_smul]
  obtain ⟨h,he⟩ := exists_smul_eq H ((g⁻¹ • P).subtype hQH) (P.subtype hPH)
  simp_rw [Sylow.smul_subtype, Subgroup.smul_def, smul_smul] at he
  have hmem := hNH (Sylow.smul_eq_iff_mem_normalizer.mp (Sylow.subtype_injective he))
  have hg : g ∈ H := H.inv_mem_iff.mp ((H.mul_mem_cancel_left h.property).mp hmem)
  exact (show g ∈ stabilizer G o from (show stabilizer G o = H from stabilizer_quotient H).symm ▸ hg)

end Erdos1160

module

public import Erdos1160.NormalizerCosetPoint

@[expose] public section

open MulAction Subgroup

namespace Erdos1160

/-- An element of order `p` in the marked subgroup fixes only its base coset. -/
theorem eq_base_of_prime_order_in_marked_stabilizer {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hp : ∀ Q : Sylow p G, Nat.card Q = p) (H : Subgroup G)
    (hNH : normalizer (P : Set G) ≤ H) (x : G ⧸ H) (z : G) (hz : orderOf z = p)
    (hzH : z ∈ H) (hzx : z • x = x) : x = ((1 : G) : G ⧸ H) := by
  let D := zpowers z
  have hD : Nat.card D = p := (Nat.card_zpowers z).trans hz
  have hpg : IsPGroup p D := IsPGroup.of_card (n := 1) (hD.trans (pow_one _).symm)
  obtain ⟨Q,hDQ⟩ := hpg.exists_le_sylow
  have he : D = Q.toSubgroup := eq_of_le_of_card_ge hDQ ((hp Q).trans hD.symm).le
  have hQH : Q.toSubgroup ≤ H := he ▸ zpowers_le.mpr hzH
  have hQx : Q.toSubgroup ≤ stabilizer G x := he ▸ zpowers_le.mpr hzx
  have hPH := P.le_normalizer.trans hNH
  obtain ⟨h,hh⟩ := exists_smul_eq H (Q.subtype hQH) (P.subtype hPH)
  rw [Sylow.smul_subtype] at hh
  have he' : (h : G) • Q = P := Sylow.subtype_injective hh
  have hPx : P.toSubgroup ≤ stabilizer G ((h : G) • x) := by
    rw [← he',stabilizer_smul_eq_stabilizer_map_conj,Sylow.coe_subgroup_smul]
    exact map_mono hQx
  have hfix := eq_base_of_sylow_le_coset_stabilizer P H hNH _ hPx
  have hbase : (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) :=
    (show h.val ∈ stabilizer G ((1 : G) : G ⧸ H) from (stabilizer_quotient H).symm ▸ h.property)
  exact (MulAction.injective (h : G)) (hfix.trans hbase.symm)

end Erdos1160

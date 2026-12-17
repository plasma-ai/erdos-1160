module

public import Erdos1160.PairedPrimeDegreeGraph
public import Erdos1160.Definitions
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.CyclicSylowInverseFusion
import Erdos1160.Order1680SimpleNormalizers

@[expose] public section

open Finset Subgroup

namespace Erdos1160.Order14784

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local instance primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem no_graph {α : Type*} (g : PairedPrime.DegreeGraph 14784 11 5 α) : False := by
  classical
  let out (x : α) := (univ.filter fun j : Fin 5 => g.left j = x).card
  have hpairs (i : Fin 5) : g.degree (g.left i) ∈ SeedThirteen.degreeStarts 14784 :=
    SeedThirteen.mem_degreeStarts (by decide)
      ⟨g.min_degree _, g.degree_dvd _, by rw [← g.step i]; exact g.degree_dvd _⟩
  have hpos (i : Fin 5) : 0 < out (g.left i) :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hle (i : Fin 5) : out (g.left i) ≤ 5 := by
    simpa [out] using card_le_card (filter_subset (fun j : Fin 5 => g.left j = g.left i) univ)
  have htest : ∀ a ∈ SeedThirteen.degreeStarts 14784, a ≠ 3 → a ≠ 7 →
      (∀ b ∈ SeedThirteen.degreeStarts 14784, b + 1 ≠ a) ∧
      ∀ v ∈ Icc 1 5, ¬ (11 : ℤ) ∣ (a : ℤ) + 2 * (v : ℕ) := by decide +kernel
  have hsource (i : Fin 5) : g.degree (g.left i) = 3 ∨ g.degree (g.left i) = 7 := by
    by_contra! hh
    obtain ⟨hno, hmod⟩ := htest _ (hpairs i) hh.1 hh.2
    have hnone (j : Fin 5) : g.right j ≠ g.left i := fun hj =>
      hno _ (hpairs j) ((g.step j).symm.trans (congrArg g.degree hj))
    apply hmod _ (mem_Icc.mpr ⟨hpos i, hle i⟩)
    simpa [out, hnone] using g.congruence (g.left i)
  have hout (i : Fin 5) : 2 ∣ out (g.left i) := by
    have hnone (j : Fin 5) : g.right j ≠ g.left i := by
      intro he
      have hj := g.step j
      rw [he] at hj
      rcases hsource i with hi | hi <;> rcases hsource j with hh | hh <;> omega
    have hmod : (11 : ℤ) ∣ (g.degree (g.left i) : ℤ) + 2 * (out (g.left i) : ℕ) := by
      simpa [out, hnone] using g.congruence (g.left i)
    have ht : ∀ v ∈ Icc 1 5, ((11 : ℤ) ∣ 3 + 2 * (v : ℕ) ∨ (11 : ℤ) ∣ 7 + 2 * (v : ℕ)) →
        2 ∣ v := by decide
    apply ht _ (mem_Icc.mpr ⟨hpos i, hle i⟩)
    rcases hsource i with hi | hi <;> rw [hi] at hmod
    · exact Or.inl hmod
    · exact Or.inr hmod
  have hsum : 2 ∣ ∑ x ∈ univ.image g.left, out x := by
    apply Finset.dvd_sum
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hout i
  have hcard : 5 = ∑ x ∈ univ.image g.left, out x := calc
    5 = (univ : Finset (Fin 5)).card := by simp
    _ = _ := card_eq_sum_card_image g.left univ
  exact (by decide : ¬ 2 ∣ 5) (hcard ▸ hsum)

theorem eleven_data (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 14784)
    (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G) :
    Nat.card P = 11 ∧ Nat.card (normalizer (P : Set G)) = 264 ∧ Nat.card (centralizer (P : Set G)) = 132 := by
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨hP, hN, hr, hcond⟩ := actual_incidence_conditions 5 (by decide : 2 < 14784) hG
    (by decide : 14784 = 11 * 1344) (by decide) hns P
  have ht : ∀ r ∈ (1344 : ℕ).divisors, primeSylowIncidenceConditions 5 14784 11 r →
      14784 / r = 264 ∨ 14784 / r = 22 := by decide +kernel
  rcases ht _ hr hcond with h | h
  · have hn := hN.trans h
    obtain ⟨hm, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
    rw [hn] at hm
    let f := P.toSubgroup.normalizerMonoidHom
    change Nat.card (centralizer (P : Set G)) * Nat.card f.range = 264 at hm
    have hdvd : Nat.card f.range ∣ 264 := hm ▸ dvd_mul_left _ _
    have h2 : Nat.card f.range ∣ 2 := Nat.dvd_gcd hdvd hd
    have htwo := ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left (by change 1 < Nat.card f.range at hlt; omega)
    rw [htwo] at hm
    exact ⟨hP, hn, by omega⟩
  · obtain ⟨x, hx, hc, hf⟩ := exists_generator_with_inverse_sylow_fusion hns P hP (hN.trans h)
    obtain ⟨g⟩ := PairedPrime.exists_degreeGraph (k := 5) (by decide : 2 < 11) (by decide) hG x hx hc hf
    exact (no_graph g).elim

end Erdos1160.Order14784

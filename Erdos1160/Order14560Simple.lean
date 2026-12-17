module

public import Erdos1160.PairedPrimeTerminalObstruction
public import Erdos1160.Definitions
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.CyclicSylowInverseFusion

@[expose] public section

open Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem gWith_order14560_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 14560 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 14560 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    let : Fact (Nat.Prime 13) := ⟨by decide⟩
    let : Fintype G := Fintype.ofFinite G
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 14560))
      rw [hG] at h
      omega
    let P : Sylow 13 G := default
    obtain ⟨hP,hN,hr,hcond⟩ := actual_incidence_conditions 3 (by decide : 2 < 14560) hG
      (by decide : 14560 = 13 * 1120) (by decide) hns P
    have ht : ∀ r ∈ (1120 : ℕ).divisors, primeSylowIncidenceConditions 3 14560 13 r →
        14560 / r = 2 * 13 := by decide +kernel
    obtain ⟨x,hx,hcent,hfusion⟩ := exists_generator_with_inverse_sylow_fusion hns P hP
      (hN.trans (ht _ hr hcond))
    obtain ⟨g⟩ := PairedPrime.exists_degreeGraph (k := 6) (by decide : 2 < 13) (by decide)
      hG x hx hcent hfusion
    have hsource : ∀ a ∈ SeedThirteen.degreeStarts 14560, a ≠ 7 →
        (∀ b ∈ SeedThirteen.degreeStarts 14560, b + 1 ≠ a) ∧
        ∀ v ∈ Icc 1 6, ¬ (13 : ℤ) ∣ (a : ℤ) + 2 * (v : ℕ) := by decide +kernel
    have hterminal : ∀ v ∈ Icc 1 6, (13 : ℤ) ∣ 8 - 2 * (v : ℕ) → v = 4 := by decide
    have h := g.terminal_fiber_dvd (s := 7) (f := 4) (fun a ha hn => by
      obtain ⟨hno,hmod⟩ := hsource a (SeedThirteen.mem_degreeStarts (by decide) ha) hn
      exact ⟨fun b hb => hno _ (SeedThirteen.mem_degreeStarts (by decide) hb),
        fun v hv hle => hmod v (mem_Icc.mpr ⟨hv,hle⟩)⟩)
      (fun v hv hle => hterminal v (mem_Icc.mpr ⟨hv,hle⟩))
    exact (by decide : ¬ 4 ∣ 6) h
  simp [gWith,he]

end Erdos1160.SeedFourteen

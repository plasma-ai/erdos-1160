module

public import Erdos1160.SharedFiveCounts
import all Erdos1160.Order7200LineFlags
import all Erdos1160.PrimeSquareLineMultiplicity
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Orbits outside the Sylow subgroups through a shared line

If a Sylow subgroup of order 25 shares just one line, its action
on the Sylow subgroups not containing that line is free.
-/

@[expose] public section

open MulAction Subgroup Erdos1160.SeedFourteen
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.PrimeSquareLineGraph

attribute [local instance] subgroupConj
local instance secondLineFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem second_line {G : Type} [Group G] [Finite G]
    (hG : ∀ S : Sylow 5 G, Nat.card S = 25) (P : Sylow 5 G) (L : Subgroup G)
    (hLP : L ≤ P.toSubgroup)
    (hmod : ¬ Nat.card (Sylow 5 G) ≡ Nat.card (Sylow 5 (normalizer (L : Set G))) [MOD 25]) :
    ∃ Q : Sylow 5 G, P ≠ Q ∧ Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 5 ∧
      L ≠ P.toSubgroup ⊓ Q.toSubgroup := by
  classical
  by_contra h
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hG P)
  have hp : P.toSubgroup ≤ normalizer (L : Set G) :=
    (le_centralizer_iff.mp (hLP.trans P.le_centralizer)).trans (centralizer_le_normalizer _)
  let x : Lines L := ⟨L, mem_orbit_self L⟩
  let s : Set (Sylow 5 G) := {Q | L ≤ Q.toSubgroup}
  let A : SubMulAction P (Sylow 5 G) :=
    { carrier := sᶜ
      smul_mem' := by
        intro g Q hQ
        change ¬ lineMem L x ((g : G) • Q)
        have hx : (g : G) • x = x :=
          Subtype.ext (mem_normalizer_iff_map_conj_eq.mp (hp g.property))
        rw [← hx, lineMem_smul]
        exact hQ }
  have hstab (Q : A) : stabilizer P Q = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    have hfix : (g : G) • (Q : Sylow 5 G) = (Q : Sylow 5 G) :=
      congrArg Subtype.val (mem_stabilizer_iff.mp hg)
    have hn : (g : G) ∈ P.toSubgroup ⊓ normalizer (Q : Sylow 5 G) :=
      ⟨g.property, Sylow.smul_eq_iff_mem_normalizer.mp hfix⟩
    rw [P.isPGroup'.inf_normalizer_sylow (Q : Sylow 5 G)] at hn
    have hne : P ≠ Q.val := fun he => Q.property (show L ≤ Q.val.toSubgroup by rw [← he]; exact hLP)
    apply Subtype.ext
    by_contra! hg'
    exact h ⟨Q.val, hne, shared_intersection_card hG hne hg' hn.1 hn.2,
      fun he => Q.property (he.le.trans inf_le_right)⟩
  have hd : Nat.card P ∣ Nat.card A := by
    let D := Quotient (orbitRel P A)
    let e : A ≃ D × P := (selfEquivSigmaOrbitsQuotientStabilizer P A).trans
      (Equiv.sigmaEquivProdOfEquiv fun d => by
        rw [hstab d.out]
        exact QuotientGroup.quotientBot.toEquiv)
    rw [Nat.card_congr e, Nat.card_prod]
    exact dvd_mul_left _ _
  have hsum := Set.ncard_add_ncard_compl s
  change Nat.card s + Nat.card A = Nat.card (Sylow 5 G) at hsum
  have hs : Nat.card s = Nat.card (Sylow 5 (normalizer (L : Set G))) :=
    overgroups_card P hLP hG
  rw [hs] at hsum
  rw [hG] at hd
  apply hmod
  rw [← hsum]
  simpa only [Nat.add_zero] using Nat.ModEq.add_left (Nat.card (Sylow 5 (normalizer (L : Set G))))
    (Nat.modEq_zero_iff_dvd.mpr hd)

end Erdos1160.PrimeSquareLineGraph

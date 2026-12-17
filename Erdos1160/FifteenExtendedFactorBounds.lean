module

public import Erdos1160.FifteenOrder12960Automorphisms
public import Erdos1160.FifteenOrdinaryFactorBounds
public import Erdos1160.FifteenSpecialFactorAutomorphisms
import all Erdos1160.Order11520NonsolvableFull
import all Erdos1160.Order12960Nonsolvable
import all Erdos1160.Order14112NonsolvableCount
import all Erdos1160.Order7680Nonsolvable
import all Erdos1160.Order8640EvenNonsolvableCount

/-! # The five remaining proper simple factor bounds -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def extendedAutCap (s : ℕ) : ℕ :=
  if s = 7680 then 1125899906842624 else
  if s = 8640 then 557256278016 else
  if s = 11520 then 28179280429056 else
  if s = 12960 then 4353564672000 else
  if s = 14112 then 39660142577319936 else
  ordinaryAutCap s

def extendedFactorCap (s : ℕ) : ℕ :=
  if s = 7680 then 1086386449611982110720 else
  if s = 8640 then 1103722102876125404020023618389515840 else
  if s = 11520 then 44183859061584440365731663043362255 else
  if s = 12960 then 1167203592310428709289612515361297371 else
  if s = 14112 then 279345220324268008 else
  ordinaryFactorCap s

def extendedFactorOrders : Finset ℕ :=
  ([7680, 8640, 11520, 12960, 14112].toFinset : Finset ℕ) ∪ ordinaryFactorOrders

theorem extended_factor_bounds {s : ℕ} (hs : s ∈ extendedFactorOrders) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ extendedAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ extendedFactorCap s := by
  by_cases h7680 : s = 7680
  · subst s
    constructor
    · intro H hi hna he
      let : IsSimpleGroup H := hi
      have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
      exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 1536) (r := 5) (M := 256)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
    · apply le_trans _ gWith_order7680_nonsolvable_le
      apply Higman.gWith_le_of_order_cover
      rintro H _ ⟨hi, hna⟩
      let : IsSimpleGroup H := hi
      exact fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
  by_cases h8640 : s = 8640
  · subst s
    constructor
    · intro H hi hna he
      let : IsSimpleGroup H := hi
      have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
      exact card_mulAut_order8640_le H he hns
    · exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans
        gWith_order8640_simple_le_even
  by_cases h11520 : s = 11520
  · subst s
    constructor
    · intro H hi hna he
      let : IsSimpleGroup H := hi
      have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
      exact card_mulAut_order11520_le H he hns
    · exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans
        Erdos1160.SeedFourteen.gWith_order11520_simple_le
  by_cases h12960 : s = 12960
  · subst s
    constructor
    · intro H hi hna he
      let : IsSimpleGroup H := hi
      have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
      exact card_mulAut_order12960_le H he hns
    · apply le_trans _ Erdos1160.SeedFourteen.nonsolvable_order12960_le
      apply Higman.gWith_le_of_order_cover
      rintro H _ ⟨hi, hna⟩
      let : IsSimpleGroup H := hi
      exact fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
  by_cases h14112 : s = 14112
  · subst s
    constructor
    · intro H hi hna he
      let : IsSimpleGroup H := hi
      exact aut_le_of_prime_generator_bound (p := 7) (r := 4) he (by decide) (by decide) (by decide)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    · apply le_trans _ Erdos1160.SeedFourteen.nonsolvable_catalogue_14112
      apply Higman.gWith_le_of_order_cover
      rintro H _ ⟨hi, hna⟩
      let : IsSimpleGroup H := hi
      exact fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
  have hm : s ∈ ordinaryFactorOrders := by
    simpa [extendedFactorOrders, h7680, h8640, h11520, h12960, h14112] using hs
  simpa [extendedAutCap, extendedFactorCap, h7680, h8640, h11520, h12960, h14112] using
    ordinary_factor_bounds hm

end Erdos1160.SeedFifteen

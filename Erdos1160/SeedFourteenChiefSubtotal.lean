module

public import Erdos1160.Order10752Count
public import Erdos1160.SeedFourteenChiefRowBounds

public section

open Finset

namespace Erdos1160.SeedFourteen

/-- Solvable orders counted by the chief-factor rows and the checked binary
and prime-power counts. -/
@[expose] def certifiedChiefOrders : Finset ℕ :=
  {8704, 8748, 8960, 10752, 11520, 12288, 12544, 12800, 14080, 15625, 15872, 16128}

private def chiefRowCap : ℕ → ℕ
  | 8704 => 36888774811344529548817
  | 8748 => 10784788378234009746090144877
  | 8960 => 228502416401488254902197544912559
  | 10752 => 56221788105617328155375911829504
  | 11520 => 586076900954549342831375570337882
  | 12288 => 1981471986697721940277116833451999232
  | 12544 => 1362570463345801441247380454616407
  | 12800 => 93005942851545027913111451765635709
  | 14080 => 933642485777207869473936214973040
  | 15625 => 2910383045673370361328125
  | 15872 => 2730745102397683645501222730271
  | 16128 => 1065783338667916750315771145949038
  | _ => 0

theorem certifiedChiefOrders_sum_le :
    (∑ n ∈ certifiedChiefOrders, gWith (fun G => Group.IsSolvable G) n) ≤ 2078713468475357596915294284264005461 := by
  calc
    _ ≤ ∑ n ∈ certifiedChiefOrders, chiefRowCap n := by
      apply sum_le_sum
      intro n hn
      simp only [certifiedChiefOrders, mem_insert, mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ChiefQuotients.quotient8704_le
      · exact ChiefQuotients.quotient8748_le
      · exact ChiefQuotients.quotient8960_le
      · exact gWith_order10752_solvable_le
      · exact ChiefQuotients.quotient11520_le
      · exact ChiefQuotients.quotient12288_le
      · exact ChiefQuotients.quotient12544_le
      · exact ChiefQuotients.quotient12800_le
      · exact ChiefQuotients.quotient14080_le
      · exact ChiefQuotients.quotient15625_le
      · exact ChiefQuotients.quotient15872_le
      · exact ChiefQuotients.quotient16128_le
    _ = _ := by decide +kernel

end Erdos1160.SeedFourteen

module

public import Erdos1160.Order720SimpleChart
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Bounding simple factors of order 720 -/

@[expose] public section

namespace Erdos1160.SeedFifteen

theorem order720_simple_factor_cap :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 720 ≤ 14666400 := by
  apply le_trans _ gWith_order720_degree_ten_chart_le
  apply Higman.gWith_le_of_order_cover
  rintro G hG ⟨h, _⟩
  let : IsSimpleGroup G := h
  exact simple_order720_degree_ten_chart G hG

end Erdos1160.SeedFifteen

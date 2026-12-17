module

public import Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.FourFourTwoEchelonBudget

/-!
# Finite mixed-kernel shape sums for pivot masks 0 through 7
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

set_option maxRecDepth 20000

private theorem shape_false_0 : tableCost' false 0 = (shapeTotals false)[0]! := by decide +kernel
private theorem shape_false_1 : tableCost' false 1 = (shapeTotals false)[1]! := by decide +kernel
private theorem shape_false_2 : tableCost' false 2 = (shapeTotals false)[2]! := by decide +kernel
private theorem shape_false_3 : tableCost' false 3 = (shapeTotals false)[3]! := by decide +kernel
private theorem shape_false_4 : tableCost' false 4 = (shapeTotals false)[4]! := by decide +kernel
private theorem shape_false_5 : tableCost' false 5 = (shapeTotals false)[5]! := by decide +kernel
private theorem shape_false_6 : tableCost' false 6 = (shapeTotals false)[6]! := by decide +kernel
private theorem shape_false_7 : tableCost' false 7 = (shapeTotals false)[7]! := by decide +kernel
private theorem shape_true_0 : tableCost' true 0 = (shapeTotals true)[0]! := by decide +kernel
private theorem shape_true_1 : tableCost' true 1 = (shapeTotals true)[1]! := by decide +kernel
private theorem shape_true_2 : tableCost' true 2 = (shapeTotals true)[2]! := by decide +kernel
private theorem shape_true_3 : tableCost' true 3 = (shapeTotals true)[3]! := by decide +kernel
private theorem shape_true_4 : tableCost' true 4 = (shapeTotals true)[4]! := by decide +kernel
private theorem shape_true_5 : tableCost' true 5 = (shapeTotals true)[5]! := by decide +kernel
private theorem shape_true_6 : tableCost' true 6 = (shapeTotals true)[6]! := by decide +kernel
private theorem shape_true_7 : tableCost' true 7 = (shapeTotals true)[7]! := by decide +kernel

end Erdos1160.FourTwoThree

module

public import Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.FourFourTwoEchelonBudget

/-!
# Finite mixed-kernel shape sums for pivot masks 8 through 15
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

set_option maxRecDepth 20000

private theorem shape_false_8 : tableCost' false 8 = (shapeTotals false)[8]! := by decide +kernel
private theorem shape_false_9 : tableCost' false 9 = (shapeTotals false)[9]! := by decide +kernel
private theorem shape_false_10 : tableCost' false 10 = (shapeTotals false)[10]! := by decide +kernel
private theorem shape_false_11 : tableCost' false 11 = (shapeTotals false)[11]! := by decide +kernel
private theorem shape_false_12 : tableCost' false 12 = (shapeTotals false)[12]! := by decide +kernel
private theorem shape_false_13 : tableCost' false 13 = (shapeTotals false)[13]! := by decide +kernel
private theorem shape_false_14 : tableCost' false 14 = (shapeTotals false)[14]! := by decide +kernel
private theorem shape_false_15 : tableCost' false 15 = (shapeTotals false)[15]! := by decide +kernel
private theorem shape_true_8 : tableCost' true 8 = (shapeTotals true)[8]! := by decide +kernel
private theorem shape_true_9 : tableCost' true 9 = (shapeTotals true)[9]! := by decide +kernel
private theorem shape_true_10 : tableCost' true 10 = (shapeTotals true)[10]! := by decide +kernel
private theorem shape_true_11 : tableCost' true 11 = (shapeTotals true)[11]! := by decide +kernel
private theorem shape_true_12 : tableCost' true 12 = (shapeTotals true)[12]! := by decide +kernel
private theorem shape_true_13 : tableCost' true 13 = (shapeTotals true)[13]! := by decide +kernel
private theorem shape_true_14 : tableCost' true 14 = (shapeTotals true)[14]! := by decide +kernel
private theorem shape_true_15 : tableCost' true 15 = (shapeTotals true)[15]! := by decide +kernel

end Erdos1160.FourTwoThree

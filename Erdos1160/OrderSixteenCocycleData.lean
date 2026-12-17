module

public import Erdos1160.BinaryPivotCertificate
public import Erdos1160.OrderSixteenMarkedTables
public import Mathlib.Data.Fin.VecNotation

/-!
# Order-sixteen cocycle data

These tables record the spanning-tree words and binary cocycle bases over each
of the fourteen order-sixteen groups. A vector code represents the
sixteen-by-sixteen array of cocycle values in row order.
-/

@[expose] public section

namespace Erdos1160

/-- The fourteen order-sixteen representatives with trivial character. -/
def orderSixteenCocycleParentId : Fin 14 → Fin 42 :=
  ![0, 2, 4, 8, 11, 14, 17, 19, 21, 25, 29, 32, 36, 39]

/-- The product on an order-sixteen quotient table. -/
def orderSixteenCocycleParentMul (i : Fin 14) : Fin 16 → Fin 16 → Fin 16 :=
  orderSixteenRepMul (orderSixteenCocycleParentId i)

/-- The labels along the chosen spanning-tree path to an element. -/
def orderSixteenGaugeWords (i : Fin 14) : Fin 16 → List (Fin 16) :=
  match i.val with
  | 0 => ![[], [1], [1, 1], [1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1], [8], [1, 8], [1, 1, 8], [1, 1, 1, 8], [1, 1, 1, 1, 8], [1, 1, 1, 1, 1, 8], [1, 1, 1, 1, 1, 1, 8], [1, 1, 1, 1, 1, 1, 1, 8]]
  | 1 => ![[], [1], [1, 1], [1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
  | 2 => ![[], [1], [1, 1], [1, 1, 1], [4], [1, 4], [1, 1, 4], [1, 1, 1, 4], [8], [1, 8], [1, 1, 8], [1, 1, 1, 8], [4, 8], [1, 4, 8], [1, 1, 4, 8], [1, 1, 1, 4, 8]]
  | 3 => ![[], [1], [1, 1], [1, 1, 1], [4], [1, 4], [1, 1, 4], [1, 1, 1, 4], [1, 1, 1, 1], [4, 1, 4], [1, 4, 1, 4], [1, 1, 4, 1, 4], [1, 1, 1, 1, 4], [4, 1], [1, 4, 1], [1, 1, 4, 1]]
  | 4 => ![[], [1], [1, 1], [1, 1, 1], [4], [1, 4], [1, 1, 4], [1, 1, 1, 4], [4, 4], [1, 4, 4], [1, 1, 4, 4], [1, 1, 1, 4, 4], [4, 4, 4], [4, 1], [1, 4, 1], [1, 1, 4, 1]]
  | 5 => ![[], [1], [1, 1], [1, 1, 1], [4], [1, 4], [1, 1, 4], [1, 1, 1, 4], [1, 1, 1, 4, 1, 4], [4, 1, 4], [1, 4, 1, 4], [1, 1, 4, 1, 4], [1, 1, 1, 4, 1], [4, 1], [1, 4, 1], [1, 1, 4, 1]]
  | 6 => ![[], [1], [1, 1], [1, 1, 1], [4], [1, 4], [1, 1, 4], [1, 1, 1, 4], [4, 4], [1, 4, 4], [1, 1, 4, 4], [1, 1, 1, 4, 4], [4, 4, 4], [1, 4, 4, 4], [1, 1, 4, 4, 4], [1, 1, 1, 4, 4, 4]]
  | 7 => ![[], [1], [2], [1, 2], [4], [1, 4], [2, 4], [1, 2, 4], [8], [1, 8], [2, 8], [1, 2, 8], [4, 8], [1, 4, 8], [2, 4, 8], [1, 2, 4, 8]]
  | 8 => ![[], [1], [2], [1, 2], [4], [1, 4], [2, 4], [2, 4, 1], [2, 2], [2, 2, 1], [2, 2, 2], [2, 1], [2, 2, 4], [4, 1], [4, 2], [2, 1, 4]]
  | 9 => ![[], [1], [2], [1, 2], [4], [1, 4], [2, 4], [1, 2, 4], [1, 1], [1, 1, 1], [1, 1, 2], [2, 1], [1, 1, 4], [1, 1, 1, 4], [4, 2], [1, 4, 2]]
  | 10 => ![[], [1], [2], [1, 2], [4], [1, 4], [2, 4], [1, 2, 4], [1, 1], [1, 1, 1], [1, 1, 2], [2, 1], [1, 1, 4], [4, 1], [4, 2], [1, 4, 2]]
  | 11 => ![[], [1], [1, 1], [1, 1, 1], [4], [4, 1], [1, 1, 4], [1, 4], [4, 4], [1, 4, 4], [1, 1, 4, 4], [4, 1, 4], [1, 4, 1], [1, 4, 1, 1], [4, 1, 1], [1, 1, 4, 1]]
  | 12 => ![[], [1], [1, 1], [1, 1, 1], [4], [4, 1], [1, 1, 4], [1, 4], [1, 1, 1, 1], [1, 1, 1, 1, 1], [4, 1, 1, 4], [4, 1, 4], [1, 1, 1, 1, 4], [1, 1, 1, 4], [4, 1, 1], [4, 1, 1, 1]]
  | _ => ![[], [1], [1, 1], [1, 1, 1], [4], [4, 1], [1, 1, 4], [1, 4], [4, 4], [1, 4, 4], [1, 1, 4, 4], [1, 1, 1, 4, 4], [4, 4, 4], [1, 1, 1, 4], [4, 1, 1], [1, 4, 4, 4]]

/-- The tree edges whose normalized factor is zero. -/
def orderSixteenGaugeEdges (i : Fin 14) : List (Fin 16 × Fin 16) :=
  match i.val with
  | 0 => [(1, 1), (1, 8), (2, 1), (2, 8), (3, 1), (3, 8), (4, 1), (4, 8), (5, 1), (5, 8), (6, 1), (6, 8), (7, 8)]
  | 1 => [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1)]
  | 2 => [(1, 1), (1, 4), (1, 8), (4, 8), (2, 1), (2, 4), (2, 8), (5, 8), (3, 4), (3, 8), (6, 8), (7, 8)]
  | 3 => [(1, 1), (1, 4), (4, 1), (2, 1), (2, 4), (5, 1), (13, 4), (3, 1), (3, 4), (6, 1), (14, 4), (8, 4), (15, 4)]
  | 4 => [(1, 1), (1, 4), (4, 1), (4, 4), (2, 1), (2, 4), (5, 1), (5, 4), (8, 4), (3, 4), (6, 1), (6, 4), (7, 4)]
  | 5 => [(1, 1), (1, 4), (4, 1), (2, 1), (2, 4), (5, 1), (13, 4), (3, 4), (6, 1), (14, 4), (7, 1), (15, 4), (12, 4)]
  | 6 => [(1, 1), (1, 4), (4, 4), (2, 1), (2, 4), (5, 4), (8, 4), (3, 4), (6, 4), (9, 4), (7, 4), (10, 4), (11, 4)]
  | 7 => [(1, 2), (1, 4), (1, 8), (2, 4), (2, 8), (4, 8), (3, 4), (3, 8), (5, 8), (6, 8), (7, 8)]
  | 8 => [(2, 2), (2, 1), (2, 4), (1, 2), (1, 4), (4, 2), (4, 1), (8, 2), (8, 1), (8, 4), (11, 4), (6, 1)]
  | 9 => [(1, 1), (1, 2), (1, 4), (2, 1), (2, 4), (4, 2), (8, 1), (8, 2), (8, 4), (3, 4), (5, 2), (9, 4)]
  | 10 => [(1, 1), (1, 2), (1, 4), (2, 1), (2, 4), (4, 1), (4, 2), (8, 1), (8, 2), (8, 4), (3, 4), (5, 2)]
  | 11 => [(1, 1), (1, 4), (4, 1), (4, 4), (2, 1), (2, 4), (7, 1), (7, 4), (5, 1), (5, 4), (6, 1), (6, 4), (12, 1)]
  | 12 => [(1, 1), (1, 4), (4, 1), (2, 1), (2, 4), (5, 1), (5, 4), (3, 1), (3, 4), (14, 1), (14, 4), (8, 1), (8, 4)]
  | _ => [(1, 1), (1, 4), (4, 1), (4, 4), (2, 1), (2, 4), (7, 4), (5, 1), (8, 4), (3, 4), (6, 4), (9, 4), (13, 4)]

/-- The free positions and their associated cocycle basis on each quotient group. -/
def orderSixteenCocycleBasisData (i : Fin 14) : List (Fin 256 × ℕ) :=
  match i.val with
  | 0 => [(248, 0x1fe03fc07f80ff01fe03fc07f80ff00fefefcfcf8f8f0f0e0e0c0c080800000), (254, 0x5454565652525a5a4a4a6a6a2a2aaaaafefefcfcf8f8f0f0e0e0c0c080800000), (255, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000)]
  | 1 => [(255, 0xfffefffcfff8fff0ffe0ffc0ff80ff00fe00fc00f800f000e000c00080000000)]
  | 2 => [(190, 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0000000000000000), (191, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000), (251, 0xff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000000000000), (252, 0x11ee33cc7788ff0011ee33cc7788ff00eeeecccc88880000eeeecccc88880000), (254, 0x444466662222aaaa1e1e3c3c7878f0f0b4b49696d2d25a5aeeeecccc88880000), (255, 0xa55aa55aa55aa55a0ff00ff00ff00ff0aaaaaaaaaaaaaaaa0000000000000000)]
  | 3 => [(254, 0x41ac47ac47a0b05e20106030e070e0e0b35eb358bf58be50f0c0d08090000000), (255, 0xbe60de60dea05eb0fdfef9fcf1f80e0e6eb06ed0aed0be500f0c0d0809000000)]
  | 4 => [(252, 0x1bbe399c7dd8f550bb449966dd2255aa144e366c7228faa0eeeecccc88880000), (254, 0x48004a044200b5feb57ab51ab5dab54ab502b100b508b4003000500090000000), (255, 0xa6ee86c8ca88b5fe5b9479d63d52b54a5bec7dcc3d80b400deee9ccc18880000)]
  | 5 => [(252, 0x118811eeddee228800cc2288660011ee6600000000cc99ccddee99cc11880000), (253, 0x284e2828e4281b4e5a9678d23c5a4bb4059c639c6350fa50ddee99cc11880000), (254, 0x4e284e4e824e7d28f03cd27896f0e11ec950af50af9c369cddee99cc11880000), (255, 0x824e82284e28b14e0f3c2d7869f01e1e509c369c3650af50ddee99cc11880000)]
  | 6 => [(252, 0x111e333c7778fff011ee33cc7788ff001eee3ccc7888f000eeeecccc88880000), (254, 0x444466662222aaaaeeeecccc88880000444466662222aaaaeeeecccc88880000), (255, 0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa0000000000000000)]
  | 7 => [(189, 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0000000000000000), (190, 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0000000000000000), (191, 0x969696969696969696969696969696960000000000000000), (222, 0x66666666000000006666666666666666000000006666666600000000), (223, 0xaaaaaaaa00000000aaaaaaaaaaaaaaaa00000000aaaaaaaa00000000), (239, 0xaaaa0000aaaa0000aaaa0000aaaaaaaa0000aaaa0000aaaa0000aaaa0000), (251, 0xff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000000000000), (253, 0x33cc33cc33cc33cc0ff00ff00ff00ff03c3c3c3c3c3c3c3c0000000000000000), (254, 0x55aa55aa33cc33cc0ff00ff0699669963c3c3c3c5a5a5a5a6666666600000000), (255, 0x96963c3c3c3c96960000aaaaaaaa000096963c3c3c3c96960000aaaaaaaa0000)]
  | 8 => [(250, 0x7e0fb10f91408e6108060302010e0e0ff180fe40be606e860f0d080f0c00000), (251, 0xa50a3ca1a1af834076e401a22ee484818427d1452527cb0d9b05208a66a0000), (252, 0x13c8ecc4ec5488cc0600dfe62010df20e8cc1bcc8bcc13a8df26c600cf000000), (253, 0x21848822df7a802ada2a2020ca3aa0a0db7e822825808a208a7a80809a6a0000), (254, 0x43c2bffeac148008abc49ffca8549768aad4962883c49fe8ac3c9408c3c00000), (255, 0x817e2be86fca781e77ee603a427ee8e86996ff3cdd78f690f960d28896aa0000)]
  | 9 => [(249, 0x3c001c2f834f03cc030e0104040c0c0ff3cfd3ef438fc30f000d02080800000), (251, 0x8102800e2aa22aa5d54a0aa0804080818000820a2eaa22aa3aaa2a80c000000), (253, 0x342c143c125ad25a91986c6608040808243c341c521a52da6f666e640c000000), (254, 0x518a739840c488cc9d6440ba4844c8c8bd66af440c88044053aa72888c800000), (255, 0x95569754a26eaa660cfc2cdc4040c0c069aa6ba8ae62a66a3ccc1cec80800000)]
  | 10 => [(248, 0x1c203c0f03cf834c030e0104040c0c0fd3eff3cfc30f438f000d02080800000), (250, 0x43834348de4f05af1984ce628142828102c1c1c335a72d84f26ce643c000000), (253, 0x380408087d1400aa3d54802a281428282c102020c3aa822883ea02a83c000000), (254, 0x425a725af8b078f05d54a0aa08040808524a527ab8f0f870a3aaa2a80c000000), (255, 0x8aae8aa2755488aa60002080201020208eaa82aa8baa8aa82040a00030000000)]
  | 11 => [(239, 0x97fe84de00cc492084de00cc48484848492096cc844897fe96cc84480000), (255, 0xcf30188e2b8e4f7cb7de7822f834b8b8778836a0c96c3b0899f09ac08c400000)]
  | 12 => [(252, 0x167ae5a4df7a587a4830b77eb7ac9768ed7ecc721248ed30a7201620c4200000), (253, 0x25a4d6685b7a947acc307b7e8472a4a4ff7ecc722100de3094682520d6200000), (255, 0x8f0ecf0ce8f0f0f07ffe3ffc3fd83fc0ceb0ccf0cf28cf303e403c0018000000)]
  | _ => [(253, 0x204c9ff64320a8ceaefe2cdc68c860602c406900bfdcaec89ecebc4ca8080000), (255, 0x8ec63d7ce8aa0044aece2c7c68a8404086cec382eaa804408eee3c6ce8280000)]

/-- Number of free coordinates in the normalized cocycle space. -/
def orderSixteenCocycleRank (i : Fin 14) : ℕ :=
  (orderSixteenCocycleBasisData i).length

/-- Packed cocycle for the specified free-coordinate vector. -/
def orderSixteenCocycleCode (i : Fin 14) (k : ℕ) : ℕ :=
  (⟨orderSixteenCocycleBasisData i, #[]⟩ : BinaryPivot.Data 256).code k

/-- The basis code for one free coordinate. -/
def orderSixteenCocycleBasis (i : Fin 14) (j : Fin (orderSixteenCocycleRank i)) : ℕ :=
  (orderSixteenCocycleBasisData i)[j.val]'(by exact j.isLt) |>.2

/-- The column assigned to an ordered pair of group labels. -/
def orderSixteenCocycleColumn (a b : Fin 16) : Fin 256 := ⟨16 * a.val + b.val, by omega⟩

/-- One cocycle value in a packed code. -/
def orderSixteenCocycleBit (word : ℕ) (a b : Fin 16) : ZMod 2 :=
  BinaryPivot.bit word (orderSixteenCocycleColumn a b)

end Erdos1160

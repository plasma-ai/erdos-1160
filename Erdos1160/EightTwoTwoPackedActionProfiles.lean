module

public import Erdos1160.BinaryAssignment
public import Erdos1160.PackedBinaryCocycleAssignments

/-!
# Packed binary action profiles for the cyclic-eight abelian kernel

The top family uses four bits. The shear family uses five bits, with its
last bit recording the nontrivial plane action. In both cases multiplication
of labels is XOR.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- Each row gives the span mask, basis, and chart exponent. -/
structure EightTwoTwoPackedActionData where
  mask : ℕ
  basisCode : ℕ
  chartExponent : ℕ
  deriving Inhabited

/-- The width and rank record the types of the family labels and its basis. -/
structure EightTwoTwoPackedActionRow (width rank : ℕ)
    extends EightTwoTwoPackedActionData

/-- Read one basis entry. -/
def EightTwoTwoPackedActionRow.basis {width rank : ℕ}
    (row : EightTwoTwoPackedActionRow width rank) (i : Fin rank) : Fin (2 ^ width) :=
  ⟨(row.basisCode >>> (width * i.val)) % 2 ^ width, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Pad the basis by identity actions for the five quotient generators. -/
def EightTwoTwoPackedActionRow.action {width rank : ℕ}
    (row : EightTwoTwoPackedActionRow width rank) (i : Fin 5) : Fin (2 ^ width) :=
  if hi : i.val < rank then row.basis ⟨i.val, hi⟩ else ⟨0, Nat.two_pow_pos _⟩

/-- The XOR word with the indicated basis coefficients. -/
def EightTwoTwoPackedActionRow.wordCode {width rank : ℕ}
    (row : EightTwoTwoPackedActionRow width rank) (coeff : ℕ) : ℕ :=
  binaryAssignment rank (fun i => (row.basisCode >>> (width * i)) % 2 ^ width) coeff

theorem EightTwoTwoPackedActionRow.wordCode_lt {width rank : ℕ}
    (row : EightTwoTwoPackedActionRow width rank) (coeff : ℕ) :
    row.wordCode coeff < 2 ^ width := by
  have hfold (L : List ℕ) (start : ℕ) (hstart : start < 2 ^ width) :
      L.foldl (fun v j =>
        if coeff.testBit j then v ^^^ ((row.basisCode >>> (width * j)) % 2 ^ width) else v) start
        < 2 ^ width := by
    induction L generalizing start with
    | nil => exact hstart
    | cons j L ih =>
        rw [List.foldl_cons]
        apply ih
        split
        · exact Nat.xor_lt_two_pow hstart (Nat.mod_lt _ (Nat.two_pow_pos _))
        · exact hstart
  exact hfold _ 0 (Nat.two_pow_pos _)

/-- Evaluate a row on its binary coefficient vector. -/
def EightTwoTwoPackedActionRow.word {width rank : ℕ}
    (row : EightTwoTwoPackedActionRow width rank) (coeff : Fin rank → ZMod 2) : Fin (2 ^ width) :=
  ⟨row.wordCode (packBinaryCoefficients coeff), row.wordCode_lt _⟩

/-- The support mask of all XOR words in the row's basis. -/
def EightTwoTwoPackedActionRow.wordMask {width rank : ℕ}
    (row : EightTwoTwoPackedActionRow width rank) : ℕ :=
  (List.range (2 ^ rank)).foldl (fun mask coeff => mask ||| (2 ^ row.wordCode coeff)) 0

def eightTwoTwoTopPackedData : Array (Array EightTwoTwoPackedActionData) := #[
  #[
    ⟨0x1, 0x0, 45⟩
  ],
  #[
    ⟨0x3, 0x1, 44⟩,
    ⟨0x5, 0x2, 44⟩,
    ⟨0x9, 0x3, 45⟩,
    ⟨0x11, 0x4, 40⟩,
    ⟨0x21, 0x5, 40⟩,
    ⟨0x41, 0x6, 40⟩,
    ⟨0x81, 0x7, 40⟩,
    ⟨0x101, 0x8, 40⟩,
    ⟨0x201, 0x9, 40⟩,
    ⟨0x401, 0xa, 40⟩,
    ⟨0x801, 0xb, 40⟩,
    ⟨0x1001, 0xc, 40⟩,
    ⟨0x2001, 0xd, 40⟩,
    ⟨0x4001, 0xe, 40⟩,
    ⟨0x8001, 0xf, 40⟩
  ],
  #[
    ⟨0xf, 0x21, 43⟩,
    ⟨0x33, 0x54, 36⟩,
    ⟨0x55, 0x64, 37⟩,
    ⟨0x69, 0x65, 36⟩,
    ⟨0x99, 0x74, 36⟩,
    ⟨0xa5, 0x75, 37⟩,
    ⟨0xc3, 0x76, 36⟩,
    ⟨0x303, 0x98, 36⟩,
    ⟨0x505, 0xa8, 37⟩,
    ⟨0x609, 0xa9, 36⟩,
    ⟨0x909, 0xb8, 36⟩,
    ⟨0xa05, 0xb9, 37⟩,
    ⟨0xc03, 0xba, 36⟩,
    ⟨0x1111, 0x84, 36⟩,
    ⟨0x1221, 0xc5, 36⟩,
    ⟨0x1441, 0xa6, 36⟩,
    ⟨0x1881, 0xc7, 36⟩,
    ⟨0x2121, 0x85, 36⟩,
    ⟨0x2211, 0x94, 36⟩,
    ⟨0x2481, 0xa7, 36⟩,
    ⟨0x2841, 0xb6, 36⟩,
    ⟨0x3003, 0xdc, 36⟩,
    ⟨0x4141, 0x86, 36⟩,
    ⟨0x4281, 0xe7, 36⟩,
    ⟨0x4411, 0xa4, 36⟩,
    ⟨0x4821, 0xe5, 36⟩,
    ⟨0x5005, 0xec, 37⟩,
    ⟨0x6009, 0xed, 36⟩,
    ⟨0x8181, 0x87, 36⟩,
    ⟨0x8241, 0x96, 36⟩,
    ⟨0x8421, 0xa5, 36⟩,
    ⟨0x8811, 0xb4, 36⟩,
    ⟨0x9009, 0xfc, 36⟩,
    ⟨0xa005, 0xfd, 37⟩,
    ⟨0xc003, 0xfe, 36⟩
  ],
  #[
    ⟨0xff, 0x654, 34⟩,
    ⟨0xf0f, 0xa98, 34⟩,
    ⟨0x3333, 0x854, 33⟩,
    ⟨0x3cc3, 0xa76, 33⟩,
    ⟨0x5555, 0xe84, 33⟩,
    ⟨0x5aa5, 0xc75, 34⟩,
    ⟨0x6699, 0xa74, 33⟩,
    ⟨0x6969, 0x865, 33⟩,
    ⟨0x9669, 0xa65, 33⟩,
    ⟨0x9999, 0x874, 33⟩,
    ⟨0xa5a5, 0x875, 34⟩,
    ⟨0xaa55, 0x964, 34⟩,
    ⟨0xc3c3, 0x876, 33⟩,
    ⟨0xcc33, 0xa54, 33⟩,
    ⟨0xf00f, 0xedc, 34⟩
  ],
  #[
    ⟨0xffff, 0xe854, 31⟩
  ]
]

def eightTwoTwoShearPackedData : Array (Array EightTwoTwoPackedActionData) := #[
  #[
    ⟨0x1, 0x0, 45⟩
  ],
  #[
    ⟨0x3, 0x1, 44⟩,
    ⟨0x5, 0x2, 44⟩,
    ⟨0x9, 0x3, 45⟩,
    ⟨0x11, 0x4, 40⟩,
    ⟨0x21, 0x5, 40⟩,
    ⟨0x41, 0x6, 40⟩,
    ⟨0x81, 0x7, 40⟩,
    ⟨0x101, 0x8, 44⟩,
    ⟨0x201, 0x9, 44⟩,
    ⟨0x401, 0xa, 44⟩,
    ⟨0x801, 0xb, 44⟩,
    ⟨0x1001, 0xc, 39⟩,
    ⟨0x2001, 0xd, 39⟩,
    ⟨0x4001, 0xe, 39⟩,
    ⟨0x8001, 0xf, 39⟩,
    ⟨0x10001, 0x10, 39⟩,
    ⟨0x20001, 0x11, 38⟩,
    ⟨0x40001, 0x12, 38⟩,
    ⟨0x80001, 0x13, 39⟩,
    ⟨0x100001, 0x14, 39⟩,
    ⟨0x200001, 0x15, 38⟩,
    ⟨0x400001, 0x16, 38⟩,
    ⟨0x800001, 0x17, 39⟩,
    ⟨0x1000001, 0x18, 39⟩,
    ⟨0x2000001, 0x19, 38⟩,
    ⟨0x4000001, 0x1a, 38⟩,
    ⟨0x8000001, 0x1b, 39⟩,
    ⟨0x10000001, 0x1c, 38⟩,
    ⟨0x20000001, 0x1d, 39⟩,
    ⟨0x40000001, 0x1e, 39⟩,
    ⟨0x80000001, 0x1f, 38⟩
  ],
  #[
    ⟨0xf, 0x41, 43⟩,
    ⟨0x33, 0xa4, 36⟩,
    ⟨0x55, 0xc4, 37⟩,
    ⟨0x69, 0xc5, 36⟩,
    ⟨0x99, 0xe4, 36⟩,
    ⟨0xa5, 0xe5, 37⟩,
    ⟨0xc3, 0xe6, 36⟩,
    ⟨0x303, 0x101, 43⟩,
    ⟨0x505, 0x102, 43⟩,
    ⟨0x609, 0x149, 43⟩,
    ⟨0x909, 0x168, 43⟩,
    ⟨0xa05, 0x122, 43⟩,
    ⟨0xc03, 0x141, 43⟩,
    ⟨0x1111, 0x184, 36⟩,
    ⟨0x1221, 0x185, 35⟩,
    ⟨0x1441, 0x186, 36⟩,
    ⟨0x1881, 0x187, 35⟩,
    ⟨0x2121, 0x1a5, 36⟩,
    ⟨0x2211, 0x1a4, 35⟩,
    ⟨0x2481, 0x1a7, 36⟩,
    ⟨0x2841, 0x1a6, 35⟩,
    ⟨0x3003, 0x1ac, 34⟩,
    ⟨0x4141, 0x1c6, 36⟩,
    ⟨0x4281, 0x1c7, 35⟩,
    ⟨0x4411, 0x1c4, 36⟩,
    ⟨0x4821, 0x1c5, 35⟩,
    ⟨0x5005, 0x1cc, 35⟩,
    ⟨0x6009, 0x1cd, 34⟩,
    ⟨0x8181, 0x1e7, 36⟩,
    ⟨0x8241, 0x1e6, 35⟩,
    ⟨0x8421, 0x1e5, 36⟩,
    ⟨0x8811, 0x1e4, 35⟩,
    ⟨0x9009, 0x1ec, 34⟩,
    ⟨0xa005, 0x1ed, 35⟩,
    ⟨0xc003, 0x1ee, 34⟩,
    ⟨0x30003, 0x230, 33⟩,
    ⟨0x50005, 0x250, 33⟩,
    ⟨0x60009, 0x251, 32⟩,
    ⟨0x90009, 0x270, 34⟩,
    ⟨0xa0005, 0x271, 34⟩,
    ⟨0xc0003, 0x272, 33⟩,
    ⟨0x110011, 0x290, 34⟩,
    ⟨0x120021, 0x291, 33⟩,
    ⟨0x140041, 0x292, 33⟩,
    ⟨0x180081, 0x293, 34⟩,
    ⟨0x210021, 0x2b0, 33⟩,
    ⟨0x220011, 0x2b1, 33⟩,
    ⟨0x240081, 0x2b2, 32⟩,
    ⟨0x280041, 0x2a6, 34⟩,
    ⟨0x300003, 0x2b4, 33⟩,
    ⟨0x410041, 0x2d0, 33⟩,
    ⟨0x420081, 0x2d1, 32⟩,
    ⟨0x440011, 0x2d2, 32⟩,
    ⟨0x480021, 0x2d3, 33⟩,
    ⟨0x500005, 0x2d4, 33⟩,
    ⟨0x600009, 0x2d5, 32⟩,
    ⟨0x810081, 0x2f0, 34⟩,
    ⟨0x820041, 0x226, 34⟩,
    ⟨0x840021, 0x2f2, 33⟩,
    ⟨0x880011, 0x264, 35⟩,
    ⟨0x900009, 0x2f4, 34⟩,
    ⟨0xa00005, 0x2f5, 34⟩,
    ⟨0xc00003, 0x2f6, 33⟩,
    ⟨0x1010101, 0x310, 34⟩,
    ⟨0x1020201, 0x311, 33⟩,
    ⟨0x1040401, 0x312, 33⟩,
    ⟨0x1080801, 0x313, 34⟩,
    ⟨0x1101001, 0x28c, 34⟩,
    ⟨0x1202001, 0x315, 33⟩,
    ⟨0x1404001, 0x2ce, 33⟩,
    ⟨0x1808001, 0x30f, 34⟩,
    ⟨0x2010201, 0x330, 33⟩,
    ⟨0x2020101, 0x331, 33⟩,
    ⟨0x2040801, 0x332, 32⟩,
    ⟨0x2080401, 0x333, 34⟩,
    ⟨0x2102001, 0x334, 33⟩,
    ⟨0x2201001, 0x2ac, 33⟩,
    ⟨0x2408001, 0x336, 32⟩,
    ⟨0x2804001, 0x32e, 33⟩,
    ⟨0x3000003, 0x338, 33⟩,
    ⟨0x4010401, 0x350, 33⟩,
    ⟨0x4020801, 0x351, 32⟩,
    ⟨0x4040101, 0x352, 32⟩,
    ⟨0x4080201, 0x353, 33⟩,
    ⟨0x4104001, 0x34e, 33⟩,
    ⟨0x4208001, 0x355, 32⟩,
    ⟨0x4401001, 0x356, 32⟩,
    ⟨0x4802001, 0x34d, 33⟩,
    ⟨0x5000005, 0x358, 33⟩,
    ⟨0x6000009, 0x359, 32⟩,
    ⟨0x8010801, 0x370, 34⟩,
    ⟨0x8020401, 0x371, 34⟩,
    ⟨0x8040201, 0x372, 33⟩,
    ⟨0x8080101, 0x373, 35⟩,
    ⟨0x8108001, 0x28f, 34⟩,
    ⟨0x8204001, 0x2ae, 33⟩,
    ⟨0x8402001, 0x2cd, 33⟩,
    ⟨0x8801001, 0x2ec, 34⟩,
    ⟨0x9000009, 0x378, 34⟩,
    ⟨0xa000005, 0x379, 34⟩,
    ⟨0xc000003, 0x37a, 33⟩,
    ⟨0x10011001, 0x38c, 33⟩,
    ⟨0x10022001, 0x391, 32⟩,
    ⟨0x10044001, 0x392, 32⟩,
    ⟨0x10088001, 0x38f, 33⟩,
    ⟨0x10100101, 0x394, 33⟩,
    ⟨0x10200201, 0x395, 32⟩,
    ⟨0x10400401, 0x396, 32⟩,
    ⟨0x10800801, 0x397, 33⟩,
    ⟨0x11000011, 0x398, 33⟩,
    ⟨0x12000021, 0x399, 32⟩,
    ⟨0x14000041, 0x39a, 32⟩,
    ⟨0x18000081, 0x39b, 33⟩,
    ⟨0x20012001, 0x20d, 34⟩,
    ⟨0x20021001, 0x22c, 33⟩,
    ⟨0x20048001, 0x24f, 33⟩,
    ⟨0x20084001, 0x26e, 34⟩,
    ⟨0x20100201, 0x3b4, 34⟩,
    ⟨0x20200101, 0x3b5, 34⟩,
    ⟨0x20400801, 0x3b6, 33⟩,
    ⟨0x20800401, 0x3b7, 35⟩,
    ⟨0x21000021, 0x3b8, 34⟩,
    ⟨0x22000011, 0x324, 34⟩,
    ⟨0x24000081, 0x3ba, 33⟩,
    ⟨0x28000041, 0x366, 35⟩,
    ⟨0x30000003, 0x3bc, 33⟩,
    ⟨0x40014001, 0x20e, 34⟩,
    ⟨0x40028001, 0x3d1, 33⟩,
    ⟨0x40041001, 0x24c, 33⟩,
    ⟨0x40082001, 0x3cd, 34⟩,
    ⟨0x40100401, 0x3d4, 34⟩,
    ⟨0x40200801, 0x3d5, 33⟩,
    ⟨0x40400101, 0x3d6, 33⟩,
    ⟨0x40800201, 0x3d7, 34⟩,
    ⟨0x41000041, 0x3d8, 34⟩,
    ⟨0x42000081, 0x3d9, 33⟩,
    ⟨0x44000011, 0x3da, 33⟩,
    ⟨0x48000021, 0x3db, 34⟩,
    ⟨0x50000005, 0x3dc, 33⟩,
    ⟨0x60000009, 0x3dd, 34⟩,
    ⟨0x80018001, 0x3f0, 33⟩,
    ⟨0x80024001, 0x22e, 33⟩,
    ⟨0x80042001, 0x3f2, 32⟩,
    ⟨0x80081001, 0x3ec, 33⟩,
    ⟨0x80100801, 0x3f4, 33⟩,
    ⟨0x80200401, 0x3f5, 33⟩,
    ⟨0x80400201, 0x3f6, 32⟩,
    ⟨0x80800101, 0x3f7, 34⟩,
    ⟨0x81000081, 0x3f8, 33⟩,
    ⟨0x82000041, 0x3f9, 33⟩,
    ⟨0x84000021, 0x3fa, 32⟩,
    ⟨0x88000011, 0x3e4, 34⟩,
    ⟨0x90000009, 0x3fc, 32⟩,
    ⟨0xa0000005, 0x3fd, 34⟩,
    ⟨0xc0000003, 0x3fe, 33⟩
  ],
  #[
    ⟨0xff, 0x18a4, 34⟩,
    ⟨0xf0f, 0x2041, 42⟩,
    ⟨0x3333, 0x3584, 32⟩,
    ⟨0x3cc3, 0x3586, 32⟩,
    ⟨0x5555, 0x3984, 34⟩,
    ⟨0x5aa5, 0x3985, 32⟩,
    ⟨0x6699, 0x39a4, 32⟩,
    ⟨0x6969, 0x39a5, 32⟩,
    ⟨0x9669, 0x3d85, 32⟩,
    ⟨0x9999, 0x3d84, 32⟩,
    ⟨0xa5a5, 0x3da5, 34⟩,
    ⟨0xaa55, 0x3da4, 32⟩,
    ⟨0xc3c3, 0x3dc6, 32⟩,
    ⟨0xcc33, 0x3dc4, 32⟩,
    ⟨0xf00f, 0x39ac, 31⟩,
    ⟨0xf000f, 0x4a30, 28⟩,
    ⟨0x330033, 0x5230, 29⟩,
    ⟨0x3c00c3, 0x5692, 28⟩,
    ⟨0x550055, 0x5a50, 28⟩,
    ⟨0x5a00a5, 0x5a91, 28⟩,
    ⟨0x660099, 0x5a51, 27⟩,
    ⟨0x690069, 0x5ab0, 28⟩,
    ⟨0x960069, 0x5251, 28⟩,
    ⟨0x990099, 0x5270, 30⟩,
    ⟨0xa500a5, 0x5650, 28⟩,
    ⟨0xaa0055, 0x5626, 30⟩,
    ⟨0xc300c3, 0x5a30, 28⟩,
    ⟨0xcc0033, 0x5a72, 28⟩,
    ⟨0xf0000f, 0x5ab4, 28⟩,
    ⟨0x3030303, 0x6230, 29⟩,
    ⟨0x30c0c03, 0x6712, 28⟩,
    ⟨0x3303003, 0x568c, 29⟩,
    ⟨0x3c0c003, 0x66ce, 28⟩,
    ⟨0x5050505, 0x6a50, 28⟩,
    ⟨0x50a0a05, 0x6b11, 28⟩,
    ⟨0x5505005, 0x6ace, 28⟩,
    ⟨0x5a0a005, 0x6b15, 28⟩,
    ⟨0x6060909, 0x6a51, 27⟩,
    ⟨0x6090609, 0x6b30, 28⟩,
    ⟨0x6609009, 0x6ad5, 27⟩,
    ⟨0x6906009, 0x6b2e, 28⟩,
    ⟨0x9060609, 0x6251, 28⟩,
    ⟨0x9090909, 0x6270, 30⟩,
    ⟨0x9606009, 0x5aae, 28⟩,
    ⟨0x9909009, 0x51ec, 30⟩,
    ⟨0xa050a05, 0x6650, 28⟩,
    ⟨0xa0a0505, 0x6671, 31⟩,
    ⟨0xa50a005, 0x66d4, 28⟩,
    ⟨0xaa05005, 0x66ae, 29⟩,
    ⟨0xc030c03, 0x6a30, 28⟩,
    ⟨0xc0c0303, 0x6a72, 28⟩,
    ⟨0xc30c003, 0x6aae, 28⟩,
    ⟨0xcc03003, 0x6acd, 28⟩,
    ⟨0xf00000f, 0x6b38, 28⟩,
    ⟨0x11111111, 0x728c, 29⟩,
    ⟨0x11222211, 0x72b1, 28⟩,
    ⟨0x11444411, 0x72d2, 27⟩,
    ⟨0x11888811, 0x730f, 29⟩,
    ⟨0x12122121, 0x7291, 28⟩,
    ⟨0x12211221, 0x72ac, 28⟩,
    ⟨0x12488421, 0x7336, 27⟩,
    ⟨0x12844821, 0x7332, 27⟩,
    ⟨0x14144141, 0x7352, 27⟩,
    ⟨0x14288241, 0x7355, 27⟩,
    ⟨0x14411441, 0x7356, 27⟩,
    ⟨0x14822841, 0x7351, 27⟩,
    ⟨0x18188181, 0x728f, 29⟩,
    ⟨0x18244281, 0x72b2, 27⟩,
    ⟨0x18422481, 0x72d1, 27⟩,
    ⟨0x18811881, 0x72ec, 29⟩,
    ⟨0x21121221, 0x522c, 29⟩,
    ⟨0x21212121, 0x62b0, 29⟩,
    ⟨0x21484821, 0x5a6e, 29⟩,
    ⟨0x21848421, 0x624f, 29⟩,
    ⟨0x22112211, 0x6690, 29⟩,
    ⟨0x22221111, 0x562c, 29⟩,
    ⟨0x22448811, 0x66d2, 27⟩,
    ⟨0x22884411, 0x666e, 30⟩,
    ⟨0x24184281, 0x6a6e, 29⟩,
    ⟨0x24248181, 0x6ab2, 27⟩,
    ⟨0x24421881, 0x6ad1, 27⟩,
    ⟨0x24812481, 0x6a0d, 29⟩,
    ⟨0x28148241, 0x524f, 29⟩,
    ⟨0x28284141, 0x566e, 30⟩,
    ⟨0x28412841, 0x5a0d, 29⟩,
    ⟨0x28821441, 0x5e2c, 30⟩,
    ⟨0x30033003, 0x722c, 28⟩,
    ⟨0x300cc003, 0x724f, 28⟩,
    ⟨0x30300303, 0x72b4, 28⟩,
    ⟨0x30c00c03, 0x72f6, 28⟩,
    ⟨0x33000033, 0x7338, 28⟩,
    ⟨0x3c0000c3, 0x737a, 28⟩,
    ⟨0x41141441, 0x524c, 29⟩,
    ⟨0x41282841, 0x7b15, 29⟩,
    ⟨0x41414141, 0x5a0e, 29⟩,
    ⟨0x41828241, 0x7b11, 29⟩,
    ⟨0x42182481, 0x7b34, 29⟩,
    ⟨0x42241881, 0x564c, 28⟩,
    ⟨0x42428181, 0x66d1, 28⟩,
    ⟨0x42814281, 0x660e, 29⟩,
    ⟨0x44114411, 0x6a0e, 29⟩,
    ⟨0x44228811, 0x6ab1, 28⟩,
    ⟨0x44441111, 0x6ad2, 27⟩,
    ⟨0x44882211, 0x7b4d, 29⟩,
    ⟨0x48128421, 0x7a91, 29⟩,
    ⟨0x48214821, 0x560e, 29⟩,
    ⟨0x48482121, 0x7acd, 29⟩,
    ⟨0x48841221, 0x5e4c, 29⟩,
    ⟨0x50055005, 0x724c, 28⟩,
    ⟨0x500aa005, 0x7b91, 28⟩,
    ⟨0x50500505, 0x72d4, 28⟩,
    ⟨0x50a00a05, 0x7b95, 28⟩,
    ⟨0x55000055, 0x7358, 28⟩,
    ⟨0x5a0000a5, 0x7b99, 28⟩,
    ⟨0x60069009, 0x4a2c, 28⟩,
    ⟨0x60096009, 0x41cd, 30⟩,
    ⟨0x60600909, 0x7ad5, 28⟩,
    ⟨0x60900609, 0x7af4, 30⟩,
    ⟨0x66000099, 0x7b59, 28⟩,
    ⟨0x69000069, 0x7b78, 30⟩,
    ⟨0x81181881, 0x7e8c, 29⟩,
    ⟨0x81242481, 0x62b2, 28⟩,
    ⟨0x81424281, 0x5a2e, 28⟩,
    ⟨0x81818181, 0x7f10, 29⟩,
    ⟨0x82142841, 0x6692, 28⟩,
    ⟨0x82281441, 0x7eac, 29⟩,
    ⟨0x82418241, 0x66d0, 28⟩,
    ⟨0x82824141, 0x662e, 29⟩,
    ⟨0x84124821, 0x6a2e, 28⟩,
    ⟨0x84218421, 0x6ab0, 28⟩,
    ⟨0x84481221, 0x7f56, 27⟩,
    ⟨0x84842121, 0x7f52, 27⟩,
    ⟨0x88118811, 0x7e90, 29⟩,
    ⟨0x88224411, 0x562e, 29⟩,
    ⟨0x88442211, 0x7ed2, 27⟩,
    ⟨0x88881111, 0x7eec, 30⟩,
    ⟨0x90066009, 0x7251, 27⟩,
    ⟨0x90099009, 0x7f8c, 28⟩,
    ⟨0x90600609, 0x72d5, 27⟩,
    ⟨0x90900909, 0x7f94, 28⟩,
    ⟨0x96000069, 0x7359, 27⟩,
    ⟨0x99000099, 0x7f98, 28⟩,
    ⟨0xa005a005, 0x7e50, 28⟩,
    ⟨0xa00a5005, 0x7e2c, 29⟩,
    ⟨0xa0500a05, 0x7ed4, 28⟩,
    ⟨0xa0a00505, 0x7ef5, 31⟩,
    ⟨0xa50000a5, 0x7f58, 28⟩,
    ⟨0xaa000055, 0x7f24, 30⟩,
    ⟨0xc003c003, 0x460e, 29⟩,
    ⟨0xc00c3003, 0x7e4c, 28⟩,
    ⟨0xc0300c03, 0x7ab4, 29⟩,
    ⟨0xc0c00303, 0x7fd6, 28⟩,
    ⟨0xc30000c3, 0x7b38, 29⟩,
    ⟨0xcc000033, 0x7fda, 28⟩,
    ⟨0xf000000f, 0x7fdc, 28⟩
  ],
  #[
    ⟨0xffff, 0x7b584, 30⟩,
    ⟨0xff00ff, 0xb4a30, 24⟩,
    ⟨0xf0f0f0f, 0xd4a30, 24⟩,
    ⟨0xff0f00f, 0xd5aae, 24⟩,
    ⟨0x33333333, 0xe522c, 25⟩,
    ⟨0x33cccc33, 0xe66d2, 23⟩,
    ⟨0x3c3cc3c3, 0xe6ab2, 23⟩,
    ⟨0x3cc33cc3, 0xe6ad1, 23⟩,
    ⟨0x55555555, 0xe6ad2, 23⟩,
    ⟨0x55aaaa55, 0xe6ab1, 24⟩,
    ⟨0x5a5aa5a5, 0xe5a91, 24⟩,
    ⟨0x5aa55aa5, 0xe564c, 24⟩,
    ⟨0x66669999, 0xd5a51, 23⟩,
    ⟨0x66996699, 0xd660e, 25⟩,
    ⟨0x69696969, 0xb560e, 25⟩,
    ⟨0x69969669, 0xa4a2c, 25⟩,
    ⟨0x96699669, 0xe6ad5, 23⟩,
    ⟨0x96966969, 0xe6a51, 23⟩,
    ⟨0x99666699, 0xe5a51, 23⟩,
    ⟨0x99999999, 0xff28c, 25⟩,
    ⟨0xa55a5aa5, 0xd5a2e, 24⟩,
    ⟨0xa5a5a5a5, 0xd5650, 24⟩,
    ⟨0xaa55aa55, 0xcda50, 24⟩,
    ⟨0xaaaa5555, 0xac5cc, 27⟩,
    ⟨0xc33c3cc3, 0xad24c, 25⟩,
    ⟨0xc3c3c3c3, 0xb460e, 25⟩,
    ⟨0xcc33cc33, 0xd460e, 25⟩,
    ⟨0xcccc3333, 0xfead2, 23⟩,
    ⟨0xf00ff00f, 0xe4a2c, 24⟩,
    ⟨0xf0f00f0f, 0xe5ab4, 24⟩,
    ⟨0xff0000ff, 0xe6b38, 24⟩
  ],
  #[
    ⟨0xffffffff, 0x1cd5a51, 20⟩
  ]
]

/-- Number of rows of the given rank in the top family. -/
def eightTwoTwoTopProfileCount (r : Fin 5) : ℕ :=
  (eightTwoTwoTopPackedData[r.val]'(by exact r.isLt)).size

/-- Number of rows of the given rank in the shear family. -/
def eightTwoTwoShearProfileCount (r : Fin 6) : ℕ :=
  (eightTwoTwoShearPackedData[r.val]'(by exact r.isLt)).size

/-- Read a top-family row at its rank. -/
def eightTwoTwoTopProfile (r : Fin 5) (i : Fin (eightTwoTwoTopProfileCount r)) :
    EightTwoTwoPackedActionRow 4 r.val :=
  ⟨(eightTwoTwoTopPackedData[r.val]'(by exact r.isLt))[i.val]'i.isLt⟩

/-- Read a shear-family row at its rank. -/
def eightTwoTwoShearProfile (r : Fin 6) (i : Fin (eightTwoTwoShearProfileCount r)) :
    EightTwoTwoPackedActionRow 5 r.val :=
  ⟨(eightTwoTwoShearPackedData[r.val]'(by exact r.isLt))[i.val]'i.isLt⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eightTwoTwo_top_profile_span :
    ∀ (r : Fin 5) (i : Fin (eightTwoTwoTopProfileCount r)),
      (eightTwoTwoTopProfile r i).mask = (eightTwoTwoTopProfile r i).wordMask := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eightTwoTwo_shear_profile_span :
    ∀ (r : Fin 6) (i : Fin (eightTwoTwoShearProfileCount r)),
      (eightTwoTwoShearProfile r i).mask = (eightTwoTwoShearProfile r i).wordMask := by
  decide +kernel

/-- Count the entries in a support mask on the thirty-two kernel elements. -/
def eightTwoTwoPackedKernelPopulation (mask : ℕ) : ℕ :=
  ((List.range 32).filter fun x => mask.testBit x).length

private theorem eightTwoTwo_bit_bool_injective :
    Function.Injective (fun b : Bool => if b then (1 : ZMod 2) else 0) := by
  intro a b h
  cases a <;> cases b <;> simp_all

private theorem eightTwoTwo_pack_xor {rank : ℕ} (u v : Fin rank → ZMod 2) :
    packBinaryCoefficients (u + v) = packBinaryCoefficients u ^^^ packBinaryCoefficients v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < rank
  · have h : BinaryPivot.bit (packBinaryCoefficients (u + v)) (⟨i, hi⟩ : Fin rank) =
        BinaryPivot.bit (packBinaryCoefficients u ^^^ packBinaryCoefficients v) (⟨i, hi⟩ : Fin rank) := by
      rw [BinaryPivot.bit_xor]
      simp only [bit_packBinaryCoefficients, Pi.add_apply]
    exact eightTwoTwo_bit_bool_injective h
  · have hbit (w : Fin rank → ZMod 2) : (packBinaryCoefficients w).testBit i = false :=
      Nat.testBit_lt_two_pow ((packBinaryCoefficients_lt w).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))
    simp [Nat.testBit_xor, hbit]

private theorem eightTwoTwo_pack_bit {rank n : ℕ} (hn : n < 2 ^ rank) :
    packBinaryCoefficients (BinaryPivot.bit (n := rank) n) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < rank
  · exact eightTwoTwo_bit_bool_injective
      (congrFun (bit_packBinaryCoefficients (BinaryPivot.bit n)) (⟨i, hi⟩ : Fin rank))
  · have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (hn.trans_le h),
      Nat.testBit_lt_two_pow ((packBinaryCoefficients_lt _).trans_le h)]

@[simp]
theorem EightTwoTwoPackedActionRow.word_zero {width rank : ℕ}
    (row : EightTwoTwoPackedActionRow width rank) : (row.word 0).val = 0 := by
  change row.wordCode (packBinaryCoefficients (0 : Fin rank → ZMod 2)) = 0
  rw [(packBinaryCoefficients_eq_zero_iff _).mpr rfl]
  exact binaryAssignment_zero _ _

theorem EightTwoTwoPackedActionRow.word_add {width rank : ℕ}
    (row : EightTwoTwoPackedActionRow width rank) (u v : Fin rank → ZMod 2) :
    (row.word (u + v)).val = (row.word u).val ^^^ (row.word v).val := by
  change row.wordCode (packBinaryCoefficients (u + v)) =
    row.wordCode (packBinaryCoefficients u) ^^^ row.wordCode (packBinaryCoefficients v)
  rw [eightTwoTwo_pack_xor]
  exact binaryAssignment_xor _ _ _ _

/-- Coefficients of a padded basis entry. -/
def EightTwoTwoPackedActionRow.actionCoefficients {width rank : ℕ}
    (_row : EightTwoTwoPackedActionRow width rank) (i : Fin 5) : Fin rank → ZMod 2 :=
  if i.val < rank then BinaryPivot.bit (2 ^ i.val) else 0

theorem EightTwoTwoPackedActionRow.actionCoefficients_apply {width rank : ℕ}
    (row : EightTwoTwoPackedActionRow width rank) (i : Fin 5) (j : Fin rank) :
    row.actionCoefficients i j = if j.val = i.val then 1 else 0 := by
  by_cases hi : i.val < rank
  · simp [actionCoefficients, hi, BinaryPivot.bit, Nat.testBit_two_pow, eq_comm]
  · have hne : j.val ≠ i.val := fun h => hi (h ▸ j.isLt)
    simp [actionCoefficients, hi, hne]

theorem EightTwoTwoPackedActionRow.word_actionCoefficients {width rank : ℕ}
    (row : EightTwoTwoPackedActionRow width rank) (i : Fin 5) :
    row.word (row.actionCoefficients i) = row.action i := by
  apply Fin.ext
  by_cases hi : i.val < rank
  · rw [actionCoefficients, ite_eq_left hi, action, dite_eq_left hi]
    change row.wordCode (packBinaryCoefficients (BinaryPivot.bit (2 ^ i.val))) = _
    rw [eightTwoTwo_pack_bit (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hi)]
    exact binaryAssignment_two_pow _ _ hi
  · rw [actionCoefficients, ite_eq_right hi, action, dite_eq_right hi]
    exact row.word_zero

private theorem eightTwoTwo_foldl_span_test_bit (L : List ℕ) (mask x : ℕ) :
    (L.foldl (fun m y => m ||| (2 ^ y)) mask).testBit x = true ↔
      mask.testBit x = true ∨ x ∈ L := by
  induction L generalizing mask with
  | nil => simp
  | cons y L ih =>
      rw [List.foldl_cons, ih]
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq, List.mem_cons]
      simp only [or_assoc, eq_comm]

theorem EightTwoTwoPackedActionRow.wordMask_mem_iff {width rank : ℕ}
    (row : EightTwoTwoPackedActionRow width rank) (x : Fin (2 ^ width)) :
    row.wordMask.testBit x.val = true ↔ ∃ coeff, row.word coeff = x := by
  have h : row.wordMask =
      ((List.range (2 ^ rank)).map row.wordCode).foldl (fun m y => m ||| (2 ^ y)) 0 := by
    simp only [EightTwoTwoPackedActionRow.wordMask, List.foldl_map]
  rw [h, eightTwoTwo_foldl_span_test_bit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, he⟩
    refine ⟨BinaryPivot.bit n, Fin.ext ?_⟩
    change row.wordCode (packBinaryCoefficients (BinaryPivot.bit n)) = _
    rwa [eightTwoTwo_pack_bit hn]
  · rintro ⟨v, rfl⟩
    exact ⟨packBinaryCoefficients v, packBinaryCoefficients_lt v, rfl⟩

theorem eightTwoTwo_top_profile_mem_iff (r : Fin 5) (i : Fin (eightTwoTwoTopProfileCount r)) (x : Fin 16) :
    (eightTwoTwoTopProfile r i).mask.testBit x.val = true ↔
      ∃ coeff, (eightTwoTwoTopProfile r i).word coeff = x := by
  rw [eightTwoTwo_top_profile_span]
  exact (eightTwoTwoTopProfile r i).wordMask_mem_iff x

theorem eightTwoTwo_shear_profile_mem_iff (r : Fin 6) (i : Fin (eightTwoTwoShearProfileCount r)) (x : Fin 32) :
    (eightTwoTwoShearProfile r i).mask.testBit x.val = true ↔
      ∃ coeff, (eightTwoTwoShearProfile r i).word coeff = x := by
  rw [eightTwoTwo_shear_profile_span]
  exact (eightTwoTwoShearProfile r i).wordMask_mem_iff x

private theorem EightTwoTwoPackedActionRow.word_injective_of_zero {width rank : ℕ}
    (row : EightTwoTwoPackedActionRow width rank)
    (hzero : ∀ coeff : Fin (2 ^ rank), row.wordCode coeff.val = 0 → coeff.val = 0) :
    Function.Injective row.word := by
  intro u v h
  have hv : (row.word (u + v)).val = 0 := by
    rw [row.word_add, h, Nat.xor_self]
  let coeff : Fin (2 ^ rank) := ⟨packBinaryCoefficients (u + v), packBinaryCoefficients_lt _⟩
  have hsum : u + v = 0 := (packBinaryCoefficients_eq_zero_iff _).mp (hzero coeff hv)
  have hbit : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide +kernel
  funext j
  exact hbit (u j) (v j) (congrFun hsum j)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem eightTwoTwo_top_profile_word_zero :
    ∀ (r : Fin 5) (i : Fin (eightTwoTwoTopProfileCount r)) (coeff : Fin (2 ^ r.val)),
      (eightTwoTwoTopProfile r i).wordCode coeff.val = 0 → coeff.val = 0 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem eightTwoTwo_shear_profile_word_zero :
    ∀ (r : Fin 6) (i : Fin (eightTwoTwoShearProfileCount r)) (coeff : Fin (2 ^ r.val)),
      (eightTwoTwoShearProfile r i).wordCode coeff.val = 0 → coeff.val = 0 := by
  decide +kernel

theorem eightTwoTwo_top_profile_word_injective (r : Fin 5) (i : Fin (eightTwoTwoTopProfileCount r)) :
    Function.Injective (eightTwoTwoTopProfile r i).word :=
  (eightTwoTwoTopProfile r i).word_injective_of_zero (eightTwoTwo_top_profile_word_zero r i)

theorem eightTwoTwo_shear_profile_word_injective (r : Fin 6) (i : Fin (eightTwoTwoShearProfileCount r)) :
    Function.Injective (eightTwoTwoShearProfile r i).word :=
  (eightTwoTwoShearProfile r i).word_injective_of_zero (eightTwoTwo_shear_profile_word_zero r i)

/-- The norm kernel supports on the packed thirty-two element model. -/
def eightTwoTwoTopNormKernels : Array ℕ :=
  #[0x11111111, 0x55555555, 0x11111111, 0xffffffff,
    0x44114411, 0xaa55aa55, 0x44114411, 0xff00ff,
    0x44441111, 0xaaaa5555, 0x44441111, 0xffff,
    0x11444411, 0x55aaaa55, 0x11444411, 0xff0000ff]

def eightTwoTwoShearNormKernels : Array ℕ :=
  #[0x11111111, 0x55555555, 0x11111111, 0xffffffff,
    0x44441111, 0xaaaa5555, 0x44441111, 0xffff,
    0x11111111, 0x55555555, 0x11111111, 0x55555555,
    0x44441111, 0x5555, 0x44441111, 0x5555,
    0x1111, 0x5555, 0x1111, 0xffff, 0x1111, 0x5555, 0x1111, 0xffff,
    0x1111, 0x5555, 0x1111, 0xaaaa5555, 0x1111, 0xaaaa5555, 0x1111, 0x5555]

/-- The numbers of square representatives modulo the norm image. -/
def eightTwoTwoTopSquareCaps : Array ℕ :=
  #[8, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

def eightTwoTwoShearSquareCaps : Array ℕ :=
  #[8, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2,
    2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 2, 2, 1]

/-- Apply a family label to the packed element `s + 8*u + 16*v`. -/
def eightTwoTwoPackedKernelAction (shear : Bool) (code x : ℕ) : ℕ :=
  let a := 1 + 2 * (code % 4)
  let s := x % 8
  let u := (x / 8) % 2
  let v := (x / 16) % 2
  let b := if shear then (code / 4) % 2 * v
    else ((code / 4) % 2 * u) ^^^ ((code / 8) % 2 * v)
  let u' := if shear then u ^^^ ((code / 8) % 2 * (s % 2)) ^^^ ((code / 16) % 2 * v) else u
  (a * s + 4 * b) % 8 + 8 * u' + 16 * v

/-- Addition in the packed kernel coordinates. -/
def eightTwoTwoPackedKernelAdd (x y : ℕ) : ℕ :=
  (x + y) % 8 + ((x ^^^ y) &&& 24)

def eightTwoTwoPackedNorm (shear : Bool) (code x : ℕ) : ℕ :=
  eightTwoTwoPackedKernelAdd x (eightTwoTwoPackedKernelAction shear code x)

def eightTwoTwoPackedNormalizedSquare (shear : Bool) (code x : ℕ) : Bool :=
  decide (eightTwoTwoPackedKernelAction shear code x = x) &&
    (List.range 32).all (fun y =>
      decide (x ≤ eightTwoTwoPackedKernelAdd x (eightTwoTwoPackedNorm shear code y)))

def eightTwoTwoPackedSquareCard (shear : Bool) (code : ℕ) : ℕ :=
  ((List.range 32).filter (eightTwoTwoPackedNormalizedSquare shear code)).length

def eightTwoTwoPackedSwapCard (normKernels : Array ℕ) (a b : ℕ) : ℕ :=
  eightTwoTwoPackedKernelPopulation (normKernels[a]! &&& normKernels[b]!)

end Erdos1160

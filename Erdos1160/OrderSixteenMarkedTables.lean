module

public import Erdos1160.OrderEightCocycleCodes
import Mathlib.Tactic.FinCases

/-!
# Marked order-sixteen representatives

The mark is a homomorphism to the additive group of order two. A model for the
normal Sylow-three family uses it to choose the action on the Sylow subgroup.
Each hexadecimal digit of a multiplication or inverse table gives one entry,
starting with the least significant digit.
-/

@[expose] public section

namespace Erdos1160

/-- Packed multiplication tables of the underlying groups. -/
def orderSixteenGroupMulCodes : Fin 15 → ℕ :=
  ![
    0x65432107edcba98f54321076dcba98fe43210765cba98fed32107654ba98fedc21076543a98fedcb1076543298fedcba076543218fedcba976543210fedcba98edcba98f65432107dcba98fe54321076cba98fed43210765ba98fedc32107654a98fedcb2107654398fedcba107654328fedcba907654321fedcba9876543210,
    0xedcba9876543210fdcba9876543210fecba9876543210fedba9876543210fedca9876543210fedcb9876543210fedcba876543210fedcba976543210fedcba986543210fedcba987543210fedcba987643210fedcba987653210fedcba987654210fedcba987654310fedcba987654320fedcba987654321fedcba9876543210,
    0x21036547a98bedcf1032547698badcfe032147658ba9cfed32107654ba98fedc65472103edcfa98b54761032dcfe98ba47650321cfed8ba976543210fedcba98a98bedcf2103654798badcfe103254768ba9cfed03214765ba98fedc32107654edcfa98b65472103dcfe98ba54761032cfed8ba947650321fedcba9876543210,
    0x210bedc7a983654f10badc76983254fe0ba9c76583214fedba9876543210fedcedc7a983654f210bdc76983254fe10bac76583214fed0ba976543210fedcba98a983654f210bedc7983254fe10badc7683214fed0ba9c7653210fedcba987654654f210bedc7a98354fe10badc7698324fed0ba9c7658321fedcba9876543210,
    0x29036d47a18be5cf18b25cf6903ad47e03a147e58b29cf6db290f6d43a187e5cedc7a983654f210bdc76983254fe10bac76583214fed0ba976543210fedcba98a18be5cf29036d47903ad47e18b25cf68b29cf6d03a147e53a187e5cb290f6d4654f210bedc7a98354fe10badc7698324fed0ba9c7658321fedcba9876543210,
    0x290be5c7a1836d4f183ad4f690b25c7e0b29c7e583a14f6d3a18f6d4b2907e5c65472103edcfa98b54761032dcfe98ba47650321cfed8ba976543210fedcba98a1836d4f290be5c790b25c7e183ad4f683a14f6d0b29c7e5b2907e5c3a18f6d4edcfa98b65472103dcfe98ba54761032cfed8ba947650321fedcba9876543210,
    0xa183e5c7290b6d4f90b2d4f6183a5c7e83a1c7e50b294f6db290f6d43a187e5c65472103edcfa98b54761032dcfe98ba47650321cfed8ba976543210fedcba98290b6d4fa183e5c7183a5c7e90b2d4f60b294f6d83a1c7e53a187e5cb290f6d4edcfa98b65472103dcfe98ba54761032cfed8ba947650321fedcba9876543210,
    0xa98b65472103edcf98ba54761032dcfe8ba947650321cfedba9876543210fedc65472103edcfa98b54761032dcfe98ba47650321cfed8ba976543210fedcba982103edcfa98b65471032dcfe98ba54760321cfed8ba947653210fedcba987654edcfa98b65472103dcfe98ba54761032cfed8ba947650321fedcba9876543210,
    0x123456789abcdef1032547698badcfe23016745ab89efcd32107654ba98fedc45670123cdef89ab54761032dcfe98ba67452301efcdab8976543210fedcba9889abcdef0123456798badcfe10325476ab89efcd23016745ba98fedc32107654cdef89ab45670123dcfe98ba54761032efcdab8967452301fedcba9876543210,
    0x123456789abcdef1032547698badcfe2b816fc5a309e74d3a907ed4b218f65c4de709a3c56f812b5cf618b2d47e903a67452301efcdab8976543210fedcba9889abcdef0123456798badcfe10325476a309e74d2b816fc5b218f65c3a907ed4c56f812b4de709a3d47e903a5cf618b2efcdab8967452301fedcba9876543210,
    0x123456789abcdef90b2d4f6183a5c7e2b816fc5a309e74dba10fe54329876dccd67892345ef01ab5cf618b2d47e903ae7c5a3816f4d2b0976543210fedcba9889abcdef01234567183a5c7e90b2d4f6a309e74d2b816fc5329876dcba10fe5445ef01abcd678923d47e903a5cf618b26f4d2b09e7c5a381fedcba9876543210,
    0x92bc5e781a34d6f98ba54761032dcfe2389ef45ab0167cdb2187ed43a90f65ccd67892345ef01ab5cf618b2d47e903ae7c5a3816f4d2b0976543210fedcba9881a34d6f092bc5e71032dcfe98ba5476ab0167cd2389ef453a90f65cb2187ed445ef01abcd678923d47e903a5cf618b26f4d2b09e7c5a381fedcba9876543210,
    0x3a96dc78b21e54f18ba54f69032dc7e290bc7e5a1834f6db2987e543a10f6dccfe5a983476d210b5cf69832d47e10ba65c78321ed4f0ba976543210fedcba988b21e54f03a96dc79032dc7e18ba54f6a1834f6d290bc7e53a10f6dcb2987e54476d210bcfe5a983d47e10ba5cf69832ed4f0ba965c78321fedcba9876543210,
    0xb21e54783a96dcf1032547698badcfea90bcfe52183476dba10fe54329876dccf6da98347e5210bdc76983254fe10ba6d478321e5cf0ba976543210fedcba9883a96dcf0b21e54798badcfe103254762183476da90bcfe5329876dcba10fe5447e5210bcf6da98354fe10badc769832e5cf0ba96d478321fedcba9876543210,
    0x83a9e5470b216dcf98ba54761032dcfe2183cfe5a90b476d3298fe54ba1076dccf6da98347e5210bdc76983254fe10ba6d478321e5cf0ba976543210fedcba980b216dcf83a9e5471032dcfe98ba5476a90b476d2183cfe5ba1076dc3298fe5447e5210bcf6da98354fe10badc769832e5cf0ba96d478321fedcba9876543210]

/-- Packed inverse tables of the underlying groups. -/
def orderSixteenGroupInvCodes : Fin 15 → ℕ :=
  ![
    0x9abcdef812345670,
    0x123456789abcdef0,
    0xdefc9ab856741230,
    0xdef41238567c9ab0,
    0xd6fc12385e749ab0,
    0xd6f49ab85e7c1230,
    0x5e7c9ab8d6f41230,
    0x56749ab8defc1230,
    0xfedcba9876543210,
    0xfe5cb29876d43a10,
    0xfe5c321876d4ba90,
    0xf65432187edcba90,
    0xf6d412387e5c9ab0,
    0xfedc123876549ab0,
    0x76541238fedc9ab0]

/-- The underlying table index of each marked representative. -/
def orderSixteenRepGroupId : Fin 42 → Fin 15 :=
  ![
    0,
    0,
    1,
    1,
    2,
    2,
    2,
    3,
    4,
    4,
    4,
    5,
    5,
    5,
    6,
    6,
    6,
    7,
    7,
    8,
    8,
    9,
    9,
    9,
    9,
    10,
    10,
    10,
    10,
    11,
    11,
    11,
    12,
    12,
    12,
    12,
    13,
    13,
    13,
    14,
    14,
    14]

/-- Packed binary character tables of the representatives. -/
def orderSixteenRepMarkCodes : Fin 42 → ℕ :=
  ![
    0x0,
    0xaaaa,
    0x0,
    0xaaaa,
    0x0,
    0x5a5a,
    0xaaaa,
    0x5a5a,
    0x0,
    0x5a5a,
    0xaaaa,
    0x0,
    0x5a5a,
    0xaaaa,
    0x0,
    0x5a5a,
    0xaaaa,
    0x0,
    0x5a5a,
    0x0,
    0x3c3c,
    0x0,
    0x3c3c,
    0x5a5a,
    0x9696,
    0x0,
    0x3c3c,
    0x5a5a,
    0xf0f0,
    0x0,
    0x3c3c,
    0x9696,
    0x0,
    0x5a5a,
    0xaaaa,
    0xf0f0,
    0x0,
    0x5a5a,
    0xf0f0,
    0x0,
    0x5a5a,
    0xf0f0]

/-- Decode a sixteen-element table entry from a packed natural number. -/
def orderSixteenLookup (code : ℕ) (i : ℕ) : Fin 16 :=
  Fin.ofNat 16 (code >>> (4 * i))

/-- The multiplication in an underlying table. -/
def orderSixteenGroupMul (j : Fin 15) (a b : Fin 16) : Fin 16 :=
  orderSixteenLookup (orderSixteenGroupMulCodes j) (16 * a.val + b.val)

/-- Inversion in an underlying table. -/
def orderSixteenGroupInv (j : Fin 15) (a : Fin 16) : Fin 16 :=
  orderSixteenLookup (orderSixteenGroupInvCodes j) a.val

/-- The multiplication in a marked representative. -/
def orderSixteenRepMul (j : Fin 42) : Fin 16 → Fin 16 → Fin 16 :=
  orderSixteenGroupMul (orderSixteenRepGroupId j)

/-- Inversion in a marked representative. -/
def orderSixteenRepInv (j : Fin 42) : Fin 16 → Fin 16 :=
  orderSixteenGroupInv (orderSixteenRepGroupId j)

/-- The binary character of a representative. -/
def orderSixteenRepCharacter (j : Fin 42) (a : Fin 16) : ZMod 2 :=
  if (orderSixteenRepMarkCodes j).testBit a.val then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem orderSixteenGroupMul_assoc (j : Fin 15) : ∀ a b c : Fin 16,
    orderSixteenGroupMul j (orderSixteenGroupMul j a b) c =
      orderSixteenGroupMul j a (orderSixteenGroupMul j b c) := by
  fin_cases j <;> decide +kernel

theorem orderSixteenGroupMul_one : ∀ (j : Fin 15) (a : Fin 16),
    orderSixteenGroupMul j 0 a = a := by
  decide +kernel

theorem orderSixteenGroupMul_inv : ∀ (j : Fin 15) (a : Fin 16),
    orderSixteenGroupMul j (orderSixteenGroupInv j a) a = 0 := by
  decide +kernel

/-- The group carried by a marked representative's multiplication table. -/
@[instance_reducible]
def orderSixteenRepGroup (j : Fin 42) : Group (Fin 16) := by
  let : Mul (Fin 16) := ⟨orderSixteenRepMul j⟩
  let : One (Fin 16) := ⟨0⟩
  let : Inv (Fin 16) := ⟨orderSixteenRepInv j⟩
  exact Group.ofLeftAxioms (orderSixteenGroupMul_assoc (orderSixteenRepGroupId j))
    (orderSixteenGroupMul_one (orderSixteenRepGroupId j)) (orderSixteenGroupMul_inv (orderSixteenRepGroupId j))

theorem orderSixteenRepCharacter_one (j : Fin 42) :
    orderSixteenRepCharacter j 0 = 0 := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
theorem orderSixteenRepCharacter_mul (j : Fin 42) :
    ∀ a b : Fin 16, orderSixteenRepCharacter j (orderSixteenRepMul j a b) =
      orderSixteenRepCharacter j a + orderSixteenRepCharacter j b := by
  fin_cases j <;> decide +kernel

end Erdos1160

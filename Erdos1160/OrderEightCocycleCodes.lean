module

public import Erdos1160.OrderEightCocycleParents

/-!
# Candidate cocycles for central extensions of order-eight groups

A code has one bit at index `8*a+b` for every pair of quotient elements.
The completeness of the candidate lists is checked separately.
-/

@[expose] public section

namespace Erdos1160

/-- The cocycle entry encoded by the bit at the ordered pair. -/
def cocycleBit (code : ℕ) (a b : Fin 8) : ZMod 2 :=
  if code.testBit (8 * a.val + b.val) then 1 else 0

/-- Candidate cocycle codes for each of the five quotient groups. -/
def cocycleCodes (i : Fin 5) : List ℕ :=
  ![[
      0x0, 0xfefcf8f0e0c08000],
    [
      0x0, 0x1e3c78f0eecc8800, 0x446622aaeecc8800, 0x5a5a5a5a00000000,
      0xaaaaaaaa00000000, 0xb496d25aeecc8800, 0xeecc8800eecc8800, 0xf0f0f0f000000000],
    [
      0x0, 0x666666660000, 0xaaaaaaaa0000, 0xcccccccc0000,
      0xaa00aaaa00aa00, 0xaa66cccc66aa00, 0xaaaa0000aaaa00, 0xaacc6666ccaa00,
      0x3c3c3c3c00000000, 0x3c3c5a5a66660000, 0x3c3c9696aaaa0000, 0x3c3cf0f0cccc0000,
      0x3c963c96aa00aa00, 0x3c965af0cc66aa00, 0x3c96963c00aaaa00, 0x3c96f05a66ccaa00,
      0x5a5a3c3c66660000, 0x5a5a5a5a00000000, 0x5a5a9696cccc0000, 0x5a5af0f0aaaa0000,
      0x5af03c96cc66aa00, 0x5af05af0aa00aa00, 0x5af0963c66ccaa00, 0x5af0f05a00aaaa00,
      0x6666000066660000, 0x6666666600000000, 0x6666aaaacccc0000, 0x6666ccccaaaa0000,
      0x66cc00aacc66aa00, 0x66cc66ccaa00aa00, 0x66ccaa0066ccaa00, 0x66cccc6600aaaa00,
      0x963c3c9600aaaa00, 0x963c5af066ccaa00, 0x963c963caa00aa00, 0x963cf05acc66aa00,
      0x96963c3caaaa0000, 0x96965a5acccc0000, 0x9696969600000000, 0x9696f0f066660000,
      0xaa0000aa00aaaa00, 0xaa0066cc66ccaa00, 0xaa00aa00aa00aa00, 0xaa00cc66cc66aa00,
      0xaaaa0000aaaa0000, 0xaaaa6666cccc0000, 0xaaaaaaaa00000000, 0xaaaacccc66660000,
      0xcc6600aa66ccaa00, 0xcc6666cc00aaaa00, 0xcc66aa00cc66aa00, 0xcc66cc66aa00aa00,
      0xcccc0000cccc0000, 0xcccc6666aaaa0000, 0xccccaaaa66660000, 0xcccccccc00000000,
      0xf05a3c9666ccaa00, 0xf05a5af000aaaa00, 0xf05a963ccc66aa00, 0xf05af05aaa00aa00,
      0xf0f03c3ccccc0000, 0xf0f05a5aaaaa0000, 0xf0f0969666660000, 0xf0f0f0f000000000],
    [
      0x0, 0x36725ab4ee6c2800, 0x4800deccdecc4800, 0x7e72847830a06000,
      0x8e82748830a06000, 0xb8f02e3cdecc4800, 0xc682aa44ee6c2800, 0xf0f0f0f000000000],
    [
      0x0, 0x7e72847830a06000, 0x8e82748830a06000, 0xf0f0f0f000000000]] i

end Erdos1160

module

public import Erdos1160.SmallGroupProfile

/-!
# Numeric fingerprints of finite group profiles

A finite set of representatives can use distinct numeric fingerprints to
certify that its full profiles differ. The check only needs the direct
implication from isomorphism to equal fingerprints.
-/

@[expose] public section

namespace Erdos1160

/-- Encode the full profile or its inexpensive refinement on square involutions. -/
def SmallGroupElementProfile.fingerprintValue (full : Bool) (p : SmallGroupElementProfile) : ℕ :=
  let central := if p.central then 1 else 0
  let involutions :=
    if full || (p.order == 2 && !p.central && 0 < p.squareRoots) then p.commutingInvolutions else 0
  let squares := if full then p.commutingSquares else 0
  let code := (((p.order * 129 + p.squareRoots) * 2 + central) * 129 + involutions) * 129 + squares
  (code + 613) ^ 13 % 2305843009213693951

/-- This aggregate is invariant under permuting the elements of a group. -/
def smallGroupProfileFingerprint (full : Bool) (profile : Multiset SmallGroupElementProfile) : ℕ :=
  (profile.map (SmallGroupElementProfile.fingerprintValue full)).sum % 2305843009213693951

/-- The fingerprint of a finite group, with its available group structure. -/
noncomputable def finiteGroupFingerprint (full : Bool) (G : FiniteGrp.{0}) : ℕ :=
  letI := Fintype.ofFinite G
  smallGroupProfileFingerprint full (smallGroupProfile G)

theorem finiteGroupFingerprint_eq_of_mulEquiv (full : Bool) {G H : FiniteGrp.{0}}
    (e : G ≃* H) : finiteGroupFingerprint full G = finiteGroupFingerprint full H := by
  unfold finiteGroupFingerprint
  exact congrArg (smallGroupProfileFingerprint full)
    (@smallGroupProfile_eq_of_mulEquiv G H _ _ (Fintype.ofFinite G) (Fintype.ofFinite H) e)

/-- A computable enumeration of the underlying type yields the same fingerprint. -/
theorem finiteGroupFingerprint_eq_of_fintype (full : Bool) (G : FiniteGrp.{0}) [Fintype G] :
    finiteGroupFingerprint full G = smallGroupProfileFingerprint full (smallGroupProfile G) := by
  unfold finiteGroupFingerprint
  exact congrArg (smallGroupProfileFingerprint full)
    (@smallGroupProfile_eq_of_mulEquiv G G _ _ (Fintype.ofFinite G) inferInstance (MulEquiv.refl G))

end Erdos1160

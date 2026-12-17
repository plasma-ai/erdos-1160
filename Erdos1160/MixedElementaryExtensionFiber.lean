module

public import Erdos1160.OddElementaryRelatorFiberCount
public import Erdos1160.OddNilpotentAut
public import Erdos1160.PrimePowerSylowAutBound
public import Erdos1160.NormalSylowTwoNilpotentComplementCount
public import Erdos1160.RelativeSylowActionCover

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- With normal Sylow two in the quotient, the binary part of the extension
count has cost linear in the order exponent of an abelian prime-power kernel. -/
theorem gWith_abelian_extensions_normal_sylow_two_le_of_sylow_bound
    {p r a s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (N : Type) [CommGroup N] [Finite N] (hN : Nat.card N = p ^ r)
    (hB : ∀ T : Sylow p (MulAut N), Nat.card T ≤ p ^ r.choose 2)
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 2 ^ a * p ^ s) (hQ2 : HasNormalSylowTwo Q) :
    gWith (fun E => Nonempty (GroupExtension N E Q))
      (p ^ r * Nat.card Q) ≤ p ^ (r.choose 2 * s + r * (s + 1).choose 2 + 2 * a * r) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A := MulAut N
  let : Finite A := Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  obtain ⟨R, hR⟩ := hQ2
  let : R.toSubgroup.Normal := hR
  let P : Sylow p Q := default
  let S : Sylow 2 A := default
  have hodd : Odd (p ^ s) := (hp.odd_of_ne_two hp2).pow
  have hnp : ¬ p ∣ 2 ^ a := fun h => hp2
    ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp (hp.dvd_of_dvd_pow h))
  have hRcard := (sylow_card_index_of_card_eq_prime_pow_mul R hQ hodd.not_two_dvd_nat).1
  have hPcard := (sylow_card_index_of_card_eq_prime_pow_mul P (hQ.trans (mul_comm _ _)) hnp).1
  have hcop : (2 ^ a).Coprime (p ^ s) := (Nat.coprime_two_left.mpr hodd).pow_left _
  have hgen : R.toSubgroup ⊔ P.toSubgroup = ⊤ :=
    (Subgroup.isComplement'_of_coprime (by rw [hRcard, hPcard, hQ])
      (by rw [hRcard, hPcard]; exact hcop)).sup_eq_top
  have hS : Nat.card S ≤ p ^ (2 * r) := by
    have hnodd : Odd (Nat.card N) := by rw [hN]; exact (hp.odd_of_ne_two hp2).pow
    have hraw := card_sylow_two_mulAut_odd_nilpotent_le hnodd S
    rw [hN, ← pow_mul, mul_comm r 2] at hraw
    exact hraw
  obtain ⟨A₀, hA₀, hcover⟩ := exists_two_normal_relative_action_cover R.toSubgroup P.toSubgroup
    R.isPGroup' P.isPGroup' hgen S hB
  have hcard : Nat.card A₀ ≤ p ^ (2 * a * r + r.choose 2 * s) := by
    have hRrank := rank_le_of_card_two_pow R hRcard
    have hPrank := rank_le_of_card_prime_pow P hp hPcard
    calc
      _ ≤ Nat.card S ^ Group.rank R * (p ^ r.choose 2) ^ Group.rank P := hA₀
      _ ≤ (p ^ (2 * r)) ^ a * (p ^ r.choose 2) ^ s :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hS _).trans
          (Nat.pow_le_pow_right (pow_pos hp.pos _) hRrank))
          (Nat.pow_le_pow_right (pow_pos hp.pos _) hPrank)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hindex : (Nat.card N).Coprime P.index := by
    rw [hN]
    exact (hp.coprime_pow_of_not_dvd P.not_dvd_index).symm
  have hraw := gWith_abelian_extension_le_of_action_cover N Q P.toSubgroup hPcard hindex A₀
    (fun _ S₀ => hcover S₀.quotientAction)
  rw [hN] at hraw
  refine hraw.trans ((Nat.mul_le_mul_right _ hcard).trans_eq ?_)
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-- The action and relator estimate for any abelian prime-power kernel. -/
theorem gWith_abelian_extensions_normal_sylow_two_le
    {p r a s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (N : Type) [CommGroup N] [Finite N] (hN : Nat.card N = p ^ r)
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 2 ^ a * p ^ s) (hQ2 : HasNormalSylowTwo Q) :
    gWith (fun E => Nonempty (GroupExtension N E Q))
      (Nat.card N * Nat.card Q) ≤ p ^ (r.choose 2 * s + r * (s + 1).choose 2 + 2 * a * r) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [hN]
  exact gWith_abelian_extensions_normal_sylow_two_le_of_sylow_bound hp hp2 N hN
    (card_sylow_mulAut_prime_pow_le_choose_two hN) Q hQ hQ2

/-- For an elementary abelian kernel, the defining-prime bound is the order
of the unitriangular subgroup. -/
theorem gWith_elementary_abelian_extensions_normal_sylow_two_le
    {p r a s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 2 ^ a * p ^ s) (hQ2 : HasNormalSylowTwo Q) :
    gWith (fun E => Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q))
      (p ^ r * Nat.card Q) ≤ p ^ (r.choose 2 * s + r * (s + 1).choose 2 + 2 * a * r) := by
  let : Fact p.Prime := ⟨hp⟩
  refine gWith_abelian_extensions_normal_sylow_two_le_of_sylow_bound hp hp2
    (ElementaryAbelianCoordinates p r) ?_ (fun T => (card_sylow_mulAut_prime_coordinates T).le) Q hQ hQ2
  change Nat.card (Fin r → ZMod p) = _
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]

end Erdos1160

/-- info: 'Erdos1160.gWith_elementary_abelian_extensions_normal_sylow_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_elementary_abelian_extensions_normal_sylow_two_le

/-- info: 'Erdos1160.gWith_abelian_extensions_normal_sylow_two_le_of_sylow_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelian_extensions_normal_sylow_two_le_of_sylow_bound

/-- info: 'Erdos1160.gWith_abelian_extensions_normal_sylow_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelian_extensions_normal_sylow_two_le

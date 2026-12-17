module

public import Erdos1160.PrimeCofactor
public import Erdos1160.SplitActionCount

import all Erdos1160.CumulativeTenPrimeTransfer
import all Erdos1160.FullIndexPrimeSylowCount

/-!
# Split counts from prime-order Sylow transfer

The Sylow subgroup can be normal, or its normalizer can centralize it.
Transfer gives a normal complement in the second case. Actions on the
complement are counted using its automorphism group's Sylow subgroup.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- If the possible nontrivial Sylow counts give a normalizer of order
coprime to (p-1), the prime-order kernel and split extension counts
bound all group classes. -/
theorem g_prime_mul_le_of_sylow_transfer_aut_bound
    {p m B : ℕ} (hp : p.Prime) (hm : 0 < m) (hcop : p.Coprime m)
    (hctrl : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD p] →
      d.val = 1 ∨ (p * (m / d.val)).Coprime (p - 1))
    (hB : 0 < B)
    (hAut : ∀ N : FiniteGrp.{0}, Nat.card N = m → ∀ S : Sylow p (MulAut N), Nat.card S ≤ B) :
    g (p * m) ≤ (m + B) * g m := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let C := FiniteGrp.of (CyclicPrime p)
  have hC : Nat.card C = p := by
    change Nat.card (CyclicPrime p) = p
    simp [CyclicPrime]
  let A := classesWith (HasNormalPrime p) (p * m)
  let D := classesWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = m ∧
    HasSplitPresentation N C G) (p * m)
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = p * m} ⊆ A ∪ D := by
    rintro _ ⟨G, hG, rfl⟩
    change Nat.card G = p * m at hG
    rcases normal_prime_or_normal_complement_of_sylow_count hp hm hcop hctrl hG with
      h | ⟨N, hn, hN⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · let : N.Normal := hn
      let P : Sylow p G := default
      have hP : Nat.card P = p := by
        have h := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1)
          (by simpa only [pow_one] using hG) (hp.coprime_iff_not_dvd.mp hcop)
        simpa only [pow_one] using h.1
      have hcomp : N.IsComplement' (P : Subgroup G) :=
        Subgroup.isComplement'_of_coprime (by rw [hN, hP, hG, Nat.mul_comm])
          (by rw [hN, hP]; exact hcop.symm)
      let e := mulEquivOfPrimeCardEq hP hC
      have hsplit := (SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
        (SemidirectProduct.congr' (MulEquiv.refl N) e)
      exact Or.inr ⟨G, ⟨hG, FiniteGrp.of N, hN, _, ⟨hsplit⟩⟩, rfl⟩
  have hA : A.ncard ≤ m * g m := normal_prime_classes_le p m hcop
  have hD : D.ncard ≤ g m * B := by
    apply gWith_split_le_of_fixed_complement_bound
    intro N hN
    let S : Sylow p (MulAut N) := default
    have hCP : IsPGroup p C := IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hC)
    simpa only [pow_one] using gWith_split_le_of_sylow_aut N C (p * m) B 1 hCP
      (cyclic_prime_rank_le_one p) S (hAut N hN S) hB
  calc
    _ ≤ (A ∪ D).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + D.ncard := Set.ncard_union_le _ _
    _ ≤ m * g m + g m * B := Nat.add_le_add hA hD
    _ = _ := by rw [Nat.mul_comm (g m), Nat.add_mul]

/--
info: 'Erdos1160.g_prime_mul_le_of_sylow_transfer_aut_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_prime_mul_le_of_sylow_transfer_aut_bound

end Erdos1160

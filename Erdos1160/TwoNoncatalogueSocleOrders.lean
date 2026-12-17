module

public import Erdos1160.FivePrimeFactorProductSocle
import all Erdos1160.AlternatingSimpleCensus

@[expose] public section

namespace Erdos1160

/-- Neither order belongs to the alternating or rank-one projective catalogue. -/
theorem not_alternating_or_projective_two_7920_29120 {S : FiniteGrp.{0}}
    (h : Nat.card S ∈ ({7920,29120} : Finset ℕ)) : ¬ IsAlternatingOrProjectiveTwoFactor S := by
  have hle : Nat.card S ≤ 29120 := by simp only [Finset.mem_insert,Finset.mem_singleton] at h; omega
  rintro ⟨_,ha | hp⟩
  · obtain ⟨r,hr,⟨e⟩⟩ := ha
    have he := two_mul_card_alternating_fin hr
    rw [← Nat.card_congr e.toEquiv] at he
    have hlt : r < 9 := by
      by_contra! hh
      have hf := Nat.factorial_le hh
      rw [← he] at hf
      norm_num at hf
      omega
    exact (by decide +kernel : ∀ n ∈ ({7920,29120} : Finset ℕ), ∀ r ∈ Finset.range 9, 2*n ≠ r.factorial)
      _ h _ (Finset.mem_range.mpr hlt) he
  · obtain ⟨b,F,f,hF,_,⟨e⟩⟩ := hp
    let : Field F := f
    let : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
    have he := card_projective_linear_two_mul_denominator F
    rw [← Nat.card_congr e.toEquiv] at he
    let q := Nat.card F
    change Nat.card S*(1+q%2)=q*(q^2-1) at he
    have hlt : q < 40 := by
      by_contra! hh
      have hf := Nat.mul_le_mul hh (Nat.sub_le_sub_right (Nat.pow_le_pow_left hh 2) 1)
      have hj := Nat.mul_le_mul hle (show 1+q%2 ≤ 2 by omega)
      change 63960 ≤ _ at hf
      omega
    exact (by decide +kernel : ∀ n ∈ ({7920,29120} : Finset ℕ), ∀ q ∈ Finset.range 40,
      n*(1+q%2) ≠ q*(q^2-1)) _ h _ (Finset.mem_range.mpr hlt) he

theorem not_five_factor_or_classical_7920_29120 {S : FiniteGrp.{0}}
    (h : Nat.card S ∈ ({7920,29120} : Finset ℕ)) : ¬ IsFiveFactorOrClassicalSocleFactor S := by
  rintro (hc | ⟨_,_,hl⟩)
  · exact not_alternating_or_projective_two_7920_29120 h hc
  · exact (by decide +kernel : ∀ d ∈ ({7920,29120} : Finset ℕ), ¬ d.primeFactorsList.length ≤ 5) _ h hl

end Erdos1160

module

public import Erdos1160.PrimeSquareLineMultiplicity
public import Erdos1160.SharedSylowPermutationDegree
import all Erdos1160.Order7200LineFlags

@[expose] public section

open Subgroup
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.SeedFourteen

theorem exists_shared_line_normalizer {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {p n m : ℕ} (hp : p.Prime) (hG : Nat.card G = n) (hn : n = p ^ 2 * m)
    (hm : ¬p ∣ m) (hm1 : 1 < m)
    (hcount : ∀ r ∈ m.divisors, 1 < r → r ≡ 1 [MOD p] → (r ≤ 32 → n ∣ r.factorial) → ¬p ^ 2 ∣ r - 1)
    (hdiv : ∀ v ∈ (p ^ 2).divisors, v < p ^ 2 → v ≠ p → p ^ 2 ∣ p ^ 2 / v)
    : ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ∣ m ∧ n ∣ H.index.factorial ∧
      ∃ b ∈ (m / H.index).divisors, 1 < b ∧ b ≡ 1 [MOD p] ∧
      ∃ k ≤ H.index, H.index % p ≤ k ∧ k * (b * (k - 1) + 1 - k) ≤ H.index ∧
        H.index * b = Nat.card (Sylow p G) * k := by
  let : Fact p.Prime := ⟨hp⟩
  have hP (P : Sylow p G) : Nat.card P = p ^ 2 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans hn) hm
  have hf (H : Subgroup G) (hH : H ≠ ⊤) : n ∣ H.index.factorial := by
    obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index H hH rfl
    have hd := card_dvd_of_injective f hf
    rwa [Nat.card_perm,Nat.card_fin,hG] at hd
  have hne (K : Subgroup G) (hk : 1 < Nat.card K) (hless : Nat.card K < n) :
      normalizer (K : Set G) ≠ ⊤ := by
    intro he
    let : K.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with rfl | rfl
    · rw [card_bot] at hk
      omega
    · rw [card_top,hG] at hless
      omega
  have hpsq : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  have hu : p ^ 2 < n := by rw [hn]; exact lt_mul_of_one_lt_right (by positivity) hm1
  let U : Sylow p G := default
  have hNU := hne U.toSubgroup ((hP U).1 ▸ hpsq) ((hP U).1 ▸ hu)
  have hi := U.card_eq_index_normalizer
  have hcnt := hcount _ (Nat.mem_divisors.mpr ⟨(hP U).2 ▸ U.card_dvd_index,by omega⟩)
    (hi ▸ (normalizer (U : Set G)).one_lt_index_of_ne_top hNU) (card_sylow_modEq_one p G)
    (fun _ => hi ▸ hf _ hNU)
  obtain ⟨P,Q,hPQ,hR⟩ := exists_shared_sylow_subgroup_of_count (fun P => (hP P).1)
    (by positivity) hcnt hdiv
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  have hNH := hne R (hR ▸ hp.one_lt) (hR ▸ (show p < n from
    (Nat.le_pow (by decide : 0 < 2)).trans_lt hu))
  have hle (T : Sylow p G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (hP T).1
    exact (le_centralizer_iff.mp (hRT.trans T.le_centralizer)).trans (centralizer_le_normalizer _)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  let A := P.subtype hPH
  let B := Q.subtype hQH
  have hA : Nat.card A = p ^ 2 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
  let : Nontrivial (Sylow p H) := ⟨⟨A,B,fun h => hPQ (Sylow.subtype_injective h)⟩⟩
  have hcard := A.card_mul_index
  rw [hA] at hcard
  have hmul : m = A.index * H.index := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p ^ 2)
    rw [← hn,← Nat.mul_assoc,hcard,H.card_mul_index,hG]
  have hiA : A.index = m / H.index := by rw [hmul,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
  have hd : Nat.card (Lines R) = H.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
    rw [card_lines_mul_normalizer, Nat.mul_comm H.index, H.card_mul_index]
  obtain ⟨k,hk,hmod,hbound,hflags⟩ := PrimeSquareLineGraph.exists_line_multiplicity_bound
    (fun T => (hP T).1) hR P (show R ≤ P.toSubgroup from inf_le_left) hd (r := Nat.card (Sylow p H)) rfl
  exact ⟨H,hNH,(hP P).2 ▸ index_dvd_of_le hPH,hf _ hNH,_,
    Nat.mem_divisors.mpr ⟨hiA ▸ A.card_dvd_index,hiA ▸ A.toSubgroup.index_ne_zero_of_finite⟩,
    Finite.one_lt_card,card_sylow_modEq_one p H,k,hk,hmod,hbound,hflags⟩

private theorem simple_zero_of_line_multiplicity {p n m : ℕ} (hp : p.Prime) (hn : n = p ^ 2 * m)
    (hm : ¬p ∣ m) (hm1 : 1 < m)
    (hcount : ∀ r ∈ m.divisors, 1 < r → r ≡ 1 [MOD p] → (r ≤ 32 → n ∣ r.factorial) → ¬p ^ 2 ∣ r - 1)
    (hdiv : ∀ v ∈ (p ^ 2).divisors, v < p ^ 2 → v ≠ p → p ^ 2 ∣ p ^ 2 / v)
    (htest : ∀ d ∈ m.divisors, 1 < d → (d ≤ 32 → n ∣ d.factorial) →
      ∀ b ∈ (m / d).divisors, 1 < b → b ≡ 1 [MOD p] →
      ∀ k ∈ Finset.range (d + 1), d % p ≤ k → ¬ k * (b * (k - 1) + 1 - k) ≤ d) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  have hEmpty : {G : FiniteGrp.{0} | Nat.card G = n ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    obtain ⟨H,hH,hi,hf,b,hb,hpos,hmod,k,hk,hmk,hbound,_⟩ :=
      exists_shared_line_normalizer hp hG hn hm hm1 hcount hdiv
    exact htest _ (Nat.mem_divisors.mpr ⟨hi,by omega⟩) (H.one_lt_index_of_ne_top hH) (fun _ => hf)
      b hb hpos hmod k (Finset.mem_range.mpr (by omega)) hmk hbound
  simp [gWith,hEmpty]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem gWith_order9408_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 9408 = 0 :=
  simple_zero_of_line_multiplicity (p := 7) (m := 192)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem gWith_order10584_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 10584 = 0 :=
  simple_zero_of_line_multiplicity (p := 7) (m := 216)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem gWith_order15288_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 15288 = 0 :=
  simple_zero_of_line_multiplicity (p := 7) (m := 312)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedFourteen

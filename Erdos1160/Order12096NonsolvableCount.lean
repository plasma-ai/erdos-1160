module

public import Erdos1160.Order6048SimpleCount
public import Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenProperCatalogue
import Erdos1160.Order6048SevenGeneratorBound

/-! # Nonsolvable groups of order 12096 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private noncomputable def order12096Aut (s : ℕ) : ℕ :=
  if s = 6048 then 1728 ^ 3 else catalogueAut s

private noncomputable def order12096Cap (s : ℕ) : ℕ :=
  if s = 6048 then 783557504099590347725722140 else catalogueCap s

private noncomputable def order12096RadicalCap (S : Finset ℕ) (d : ℕ) : ℕ :=
  let c := ∑ s ∈ S.filter (· ∣ d), order12096Cap s * (order12096Aut s / s) ^ (d / s).primeFactorsList.length
  if d ∈ properTerminalOrders then min (properTerminalCap d) c else c

theorem gWith_order12096_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 12096 ≤
      gWith (fun G => IsSimpleGroup G) 12096 +
      694216336371371147278620168766736 := by
  let n : ℕ := 12096
  let fuel : ℕ := 8
  let S : Finset ℕ := {168,336,504,1008,1344,1512,2016,3024,4032,6048}
  let D : Finset ℕ := {168,336,504,672,1008,1344,1512,2016,3024,4032,6048}
  have hn : 1 < n := by decide
  have hn0 : 0 < n := by omega
  have hsn : ∀ s ∈ S, s ∣ n ∧ s ≠ n := by decide +kernel
  have hpair : ∀ a ∈ insert n S, ∀ b ∈ insert n S, ¬ a * b ∣ n := by decide +kernel
  have hD : ∀ d ∈ socleFactoredDivisors n, d ≠ n → (∃ s ∈ S, s ∣ d) → d ∈ D := by decide +kernel
  have hdn : ∀ d ∈ D, d ∣ n ∧ 1 < d ∧ d ≠ n ∧ n ≤ 2^fuel*d := by decide +kernel
  have hc (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hns : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ n) : Nat.card H = n ∨ Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    have ht : ∀ m ∈ socleFactoredDivisors n, m = n ∨ m ∈ S ∨ extraExcluded m := by decide +kernel
    rcases ht _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn0.ne'⟩) with he | he | he
    · exact Or.inl he
    · exact Or.inr he
    · exact (extraExcluded_false H hns he).elim
  have hS : ∀ s ∈ S, s = 6048 ∨ s ∈ catalogueOrders := by decide +kernel
  have haut (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hna : ¬ IsMulCommutative H)
      (hs : Nat.card H ∈ S) : Nat.card (MulAut H) ≤ order12096Aut (Nat.card H) := by
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 6048
    · have hns : ¬ Group.IsSolvable H := fun h => hna (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h))
      simp only [order12096Aut, he]
      exact card_mulAut_order6048_le H he hns
    · simpa [order12096Aut, he] using catalogueAut_le H hi hna ((hS _ hs).resolve_left he)
  have hcap (s : ℕ) (hs : s ∈ S) :
      gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ order12096Cap s := by
    by_cases he : s = 6048
    · subst s
      exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans gWith_order6048_simple_le
    · simpa [order12096Cap, he] using catalogueCap_le ((hS _ hs).resolve_left he)
  have hself : gWith (fun G => solvableRadical G = ⊥) n ≤
      gWith (fun G => IsSimpleGroup G) n + (∑ s ∈ S.filter (· ∣ n), order12096Cap s * (order12096Aut s / s) ^ (n / s).primeFactorsList.length) := by
    have hh := radical_free_le_simple_add_proper_socle_cost hn S order12096Aut order12096Cap
      (fun h => (hsn _ h).2 rfl) hc hpair (fun H hi hna h => haut H hi hna h)
      (fun _ h => hcap _ h) (le_rfl (a := gWith (fun G => IsSimpleGroup G) n))
    simpa only [filter_true_of_mem (fun s h => (hsn s h).1)] using hh
  have hproper (d : ℕ) (hd : d ∈ D) : gWith (fun G => solvableRadical G = ⊥) d ≤ order12096RadicalCap S d := by
    obtain ⟨hdv,hgt,hne,_⟩ := hdn _ hd
    have hh := radical_free_le_single_simple_socle_cost hgt (S.filter (· ∣ d)) order12096Aut order12096Cap
      (fun H hi hns hdiv => mem_filter.mpr ⟨(hc H hi hns (hdiv.trans hdv)).resolve_left
        (fun he => hne (Nat.dvd_antisymm hdv (he ▸ hdiv))),hdiv⟩)
      (fun a ha b hb he => hpair a (mem_insert_of_mem (mem_filter.mp ha).1) b
        (mem_insert_of_mem (mem_filter.mp hb).1) (he.trans hdv))
      (fun H hi hna h => haut H hi hna (mem_filter.mp h).1)
      (fun _ h => hcap _ (mem_filter.mp h).1)
    unfold order12096RadicalCap
    split
    · exact le_min (properTerminalCap_sound ‹_›) hh
    · exact hh
  let B (d : ℕ) := if d = n then gWith (fun G => IsSimpleGroup G) n + (∑ s ∈ S.filter (· ∣ n), order12096Cap s * (order12096Aut s / s) ^ (n / s).primeFactorsList.length) else order12096RadicalCap S d
  have hcov (G : FiniteGrp.{0}) (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) :
      Nat.card (G ⧸ solvableRadical G) ∈ insert n D :=
    single_socle_terminal_of_aut_divisor (S := insert n S) (fun H hi hs h => mem_insert.mpr (hc H hi hs h))
      (fun H _ hm d hd hh _ => mem_insert.mpr (by
        by_cases he : d = n
        · exact Or.inl he
        · refine Or.inr (hD _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn0.ne'⟩) he ?_)
          exact ⟨_,(mem_insert.mp hm).resolve_left (fun h => he (Nat.dvd_antisymm hd (h ▸ hh))),hh⟩))
      hpair G hG hns
  have hl := nonsolvable_le_sum_of_radical_quotient_cost (fuel := fuel) hn0 (insert n D) B hcov
    (fun d hd => by rcases mem_insert.mp hd with rfl | h
                    · simpa [B] using hself
                    · simpa [B,(hdn _ h).2.2.1] using hproper _ h)
    (fun d hd => by rcases mem_insert.mp hd with rfl | h
                    · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
                    · exact (hdn _ h).2.2.2)
  rw [sum_insert (fun h => (hdn _ h).2.2.1 rfl)] at hl
  have he : refinedRadicalChiefLiftMultiplier n fuel n = 1 := by
    cases fuel <;> simp [refinedRadicalChiefLiftMultiplier, radicalChiefLiftMultiplier]
  simp only [B,ite_eq_left rfl,he,mul_one] at hl
  have hsumb : (∑ d ∈ D, B d * refinedRadicalChiefLiftMultiplier d fuel n) =
      ∑ d ∈ D, order12096RadicalCap S d * refinedRadicalChiefLiftMultiplier d fuel n := by
    apply sum_congr rfl
    intro d hd
    simp [B,(hdn _ hd).2.2.1]
  rw [hsumb] at hl
  rw [Nat.add_assoc] at hl
  exact hl.trans (Nat.add_le_add_left (by decide +kernel) _)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order12096_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order12096_nonsolvable_le

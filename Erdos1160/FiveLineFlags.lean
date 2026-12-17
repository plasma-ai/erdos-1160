module

public import Erdos1160.PrimeSquareLineMultiplicity
import all Erdos1160.PrimeSquareLineMultiplicity
import all Erdos1160.Order7200LineFlags

@[expose] public section

open MulAction Subgroup Finset
open scoped Pointwise
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.PrimeSquareLineGraph

attribute [local instance] subgroupConj
local instance fiveLineFlagsPrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem five_line_flag_count {G : Type} [Group G] [Finite G] {L : Subgroup G}
    (hG : ∀ P : Sylow 5 G, Nat.card P = 5 ^ 2) (P : Sylow 5 G) (hLP : L ≤ P.toSubgroup)
    {d r : ℕ} (hd : Nat.card (Lines L) = d) (hr : Nat.card (Sylow 5 (normalizer (L : Set G))) = r) :
    d * r = Nat.card (Sylow 5 G) * Nat.card {x : Lines L // x.val ≤ P.toSubgroup} := by
  classical
  let := Fintype.ofFinite (Lines L)
  let := Fintype.ofFinite (Sylow 5 G)
  let col (Q : Sylow 5 G) := Finset.univ.filter fun x : Lines L => lineMem L x Q
  let row (x : Lines L) := Finset.univ.filter fun Q : Sylow 5 G => lineMem L x Q
  have hcol' (Q : Sylow 5 G) : (col Q).card = (col P).card := by
    obtain ⟨g,hg⟩ := exists_smul_eq G Q P
    let e := (MulAction.toPerm g : Equiv.Perm (Lines L)).subtypeEquiv
      (p := fun x => lineMem L x Q) (q := fun x => lineMem L x P)
      (fun x => hg ▸ (lineMem_smul g x Q).symm)
    simpa [col,Fintype.card_subtype] using Fintype.card_congr e
  have hrow (x : Lines L) : (row x).card = r := by
    simpa [row,Nat.card_eq_fintype_card,Fintype.card_subtype] using row_card P hLP hG hr x
  have he : d*r = Nat.card (Sylow 5 G) * (col P).card := calc
    _ = ∑ x : Lines L, (row x).card := by
      simp only [hrow,Finset.sum_const,Finset.card_univ,smul_eq_mul]
      rw [← Nat.card_eq_fintype_card,hd]
    _ = ∑ Q : Sylow 5 G, (col Q).card := by
      simp only [row,col,Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := by simp [hcol',Nat.card_eq_fintype_card]
  rw [he]
  congr 1
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun hx => (Finset.mem_filter.mp hx).2,fun hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩)

theorem five_line_le_normalizer_iff {G : Type} [Group G] [Finite G] {L : Subgroup G}
    (hG : ∀ P : Sylow 5 G, Nat.card P = 5 ^ 2) (hL : Nat.card L = 5) (x y : Lines L) :
    x.val ≤ normalizer (y.val : Set G) ↔ ∃ Q : Sylow 5 G, x.val ≤ Q.toSubgroup ∧ y.val ≤ Q.toSubgroup := by
  constructor
  · intro h
    have hp (x : Lines L) : IsPGroup 5 x.val := IsPGroup.of_card (n := 1) (by simpa using card_line hL x)
    obtain ⟨Q,hQ⟩ := ((hp x).to_sup_of_normal_right' (hp y) h).exists_le_sylow
    exact ⟨Q,le_sup_left.trans hQ,le_sup_right.trans hQ⟩
  · rintro ⟨Q,hx,hy⟩
    exact hx.trans ((lineMem_iff_normalizes hG hL y Q).mp hy)

end Erdos1160.PrimeSquareLineGraph

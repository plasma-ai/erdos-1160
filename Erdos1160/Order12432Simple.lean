module

public import Erdos1160.Order12432CharacterColumns
public import Erdos1160.Order12432TripleFusion

@[expose] public section

namespace Erdos1160.SeedFourteen

theorem gWith_order12432_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 12432 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 12432 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 12432))
      rw [hG] at h
      omega
    obtain ⟨x,hx,hcent,hfusion⟩ := exists_order12432_triple_fusion G hG hns
    let : Fintype G := Fintype.ofFinite G
    exact Order12432.false_of_order12432_triple_fusion hG x hx hcent hfusion
  simp [gWith,he]

end Erdos1160.SeedFourteen

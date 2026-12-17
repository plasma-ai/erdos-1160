module

public import Erdos1160.Order4032DihedralMoverCount
public import Erdos1160.Order4032NonsolvableReduction
import Erdos1160.Order4032SevenNormalizerMaximal
import Erdos1160.Order4032SimpleSmallIndex
import Erdos1160.Order4032SylowFusion
import all Erdos1160.Order1980Simple

/-!
# The full nonsolvable class count at order 4032
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem small_faithful_action_of_order4032_small_index (G : FiniteGrp.{0})
    [IsSimpleGroup G] (h : Order4032SmallIndex G) : Order4032.SmallFaithfulAction G := by
  obtain ⟨H, hH, hd⟩ := h
  have hcore : H.normalCore = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
      (fun h => hH (top_le_iff.mp (h ▸ H.normalCore_le)))
  let f := MulAction.toPermHom G (G ⧸ H)
  let e := (Finite.equivFin (G ⧸ H)).trans (finCongr H.index_eq_card.symm)
  have hf : Function.Injective f :=
    (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hcore)
  exact ⟨H.index, hd, e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp hf⟩

private theorem order4032_has_maximal_dihedral_mover (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 4032) (hns : ¬ Group.IsSolvable G) : Order4032.HasMaximalDihedralMover G := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  have hs := order4032_simple_sylow_seven G hG hns
  obtain ⟨hP, hI⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 576) hG (by decide)
  have hP' : Nat.card P = 7 := hP
  have hN : Nat.card N = 14 := by
    have h := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hs, hG] at h
    omega
  let : IsCyclic P := isCyclic_of_prime_card hP'
  let : IsMulCommutative P := IsCyclic.isMulCommutative
  have hPC : P.toSubgroup ≤ C := P.toSubgroup.le_centralizer
  have hCN : C ≤ N := centralizer_le_normalizer _
  have hC_lt : Nat.card C < 14 := (card_lt_of_lt (lt_of_le_not_ge hCN
    (noncentral_sylow_normalizer_of_simple P (by rw [hP']; decide) (by rw [hI]; decide)))).trans_eq hN
  have hCd : Nat.card C ∣ 14 := hN ▸ card_dvd_of_le hCN
  have hC7 : 7 ∣ Nat.card C := hP' ▸ card_dvd_of_le hPC
  have test : ∀ d ∈ (14 : ℕ).divisors, 7 ∣ d → d < 14 → d = 7 := by decide +kernel
  have hC : Nat.card C = 7 := test _ (Nat.mem_divisors.mpr ⟨hCd, by decide⟩) hC7 hC_lt
  have hCP : C = P.toSubgroup := (eq_of_le_of_card_ge hPC (hC.trans hP'.symm).le).symm
  exact Order4032.hasMaximalDihedralMover_of_sylow G hG
    (small_faithful_action_of_order4032_small_index G (order4032_simple_small_index G hG hns))
    P (order4032_isCoatom_sylow_seven_normalizer hG hs P hCP) hN

/-- Every simple nonsolvable group of order 4032 is counted by the marked degree-28 action. -/
theorem gWith_order4032_nonsolvable_simple_le :
    gWith (fun G => ¬ Group.IsSolvable G ∧ IsSimpleGroup G) 4032 ≤ 922797700471728512 := by
  have h : classesWith (fun G => ¬ Group.IsSolvable G ∧ IsSimpleGroup G) 4032 ⊆
      classesWith Order4032.HasMaximalDihedralMover 4032 := by
    rintro _ ⟨G, ⟨hG, hclass⟩, rfl⟩
    let : IsSimpleGroup G := hclass.2
    exact ⟨G, ⟨hG, order4032_has_maximal_dihedral_mover G hG hclass.1⟩, rfl⟩
  exact (Set.ncard_le_ncard h (classesWith_finite _ _)).trans (Order4032.gWith_maximal_dihedral_mover_le 4032)

/-- There are at most 2,229,598,103,801,993,856 nonsolvable classes at order 4032. -/
theorem gWith_order4032_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 4032 ≤ 2229598103801993856 :=
  (gWith_order4032_nonsolvable_le_of_simple_cap gWith_order4032_nonsolvable_simple_le).trans_eq (by decide)

end Erdos1160

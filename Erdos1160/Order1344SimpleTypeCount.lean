module

public import Erdos1160.Order1344Count
import all Erdos1160.Order1344Count
import Erdos1160.Order1344FaithfulEight
import Erdos1160.Order1344RegularInvolutionCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation

/-!
# Two permutation families suffice for simple groups of order 1344
-/

@[expose] public section

namespace Erdos1160

private theorem order1344_no_quotient {G Q : FiniteGrp.{0}} [IsSimpleGroup G] (hG : Nat.card G = 1344)
    {q : ℕ} (hQ : Nat.card Q = q) (hq : 1 < q) (hlt : q < 1344)
    (f : G →* Q) (hf : Function.Surjective f) : False := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h | h
  · have he := Nat.card_congr (Equiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp h, hf⟩)
    rw [hG, hQ] at he
    omega
  · have hall (a : Q) : a = 1 := by
      obtain ⟨x, rfl⟩ := hf a
      exact MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top x)
    let : Subsingleton Q := ⟨fun a b => (hall a).trans (hall b).symm⟩
    have he := Nat.card_unique (α := Q)
    rw [hQ] at he
    omega

/-- In the order-1344 cover the six extension families all have nontrivial proper normal subgroups. -/
theorem gWith_order1344_nonabelian_simple_le :
    gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) 1344 ≤ 361483781088 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![HasOrder1344EightPointModel, HasOrder1344RegularInvolutionModel]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1344)
    (P := fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) (by
      rintro G hG ⟨hs, _⟩
      let : IsSimpleGroup G := hs
      have hnorm {k : ℕ} (hk : 1 < k) (hlt : k < 1344) (h : HasNormalPrime k G) : False := by
        obtain ⟨N, hN, hc⟩ := h
        let : N.Normal := hN
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with hh | hh
        · rw [hh, Subgroup.card_bot] at hc; omega
        · rw [hh, Subgroup.card_top, hG] at hc; omega
      have hsplit {k q : ℕ} (hq : 1 < q) (hlt : q < 1344) (h : HasOrder1344Split k q G) : False := by
        obtain ⟨N, _, Q, hQ, a, ⟨e⟩⟩ := h
        exact order1344_no_quotient hG hQ hq hlt (SemidirectProduct.rightHom.comp e.toMonoidHom)
          (SemidirectProduct.rightHom_surjective.comp e.surjective)
      have hext {q k : ℕ} (hq : 1 < q) (hlt : q < 1344) (h : HasOrder1344EightSylowQuotient q k G) : False := by
        obtain ⟨Q, hQ, _, N, _, ⟨e⟩⟩ := h
        exact order1344_no_quotient hG hQ hq hlt e.rightHom e.rightHom_surjective
      obtain ⟨i, hi⟩ := order1344_cover G hG
      fin_cases i
      · exact (hnorm (k := 7) (by decide) (by decide) hi).elim
      · exact (hnorm (k := 3) (by decide) (by decide) hi).elim
      · exact (hsplit (k := 192) (q := 7) (by decide) (by decide) hi).elim
      · exact (hsplit (k := 448) (q := 3) (by decide) (by decide) hi).elim
      · exact (hext (q := 336) (k := 4) (by decide) (by decide) hi).elim
      · exact (hext (q := 168) (k := 8) (by decide) (by decide) hi).elim
      · exact ⟨0, hi⟩
      · exact ⟨1, hi⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  exact h.trans (Nat.add_le_add gWith_order1344_eight_point_model_le gWith_order1344_regular_involution_model_le)

end Erdos1160

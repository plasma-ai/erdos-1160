module

public import Erdos1160.Order2520MoverGeneration
public import Erdos1160.Order2520SmallerMoverCount
public import Erdos1160.Order2520SylowSevenCount
import all Erdos1160.Order1980Simple

/-!
# The degree-15 and degree-21 covers of the smaller branches
-/

@[expose] public section

open Equiv MulAction Subgroup Finset

namespace Erdos1160.Order2520

def NonmaximalSeven (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ ∃ (P : Sylow 7 G) (M : Subgroup G), normalizer (P : Set G) < M ∧ M ≠ ⊤

def MaximalSmallFive (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ Nat.card (Sylow 5 G) = 21 ∧ ∃ P : Sylow 7 G, IsCoatom (normalizer (P : Set G))

theorem seven_count (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 2520) :
    Nat.card (Sylow 7 G) = 120 ∧ (Nat.card (Sylow 5 G) = 21 ∨ Nat.card (Sylow 5 G) = 126) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  obtain ⟨hP,hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 360) hG (by decide)
  apply order2520_simple_sylow_seven_and_five_counts
  · intro hs
    have hc := IsSimpleGroup.comm_iff_isSolvable.mpr hs
    exact noncentral_sylow_normalizer_of_simple P (by omega) (by omega)
      (fun g _ => mem_centralizer_iff.mpr (fun h _ => hc h g))
  · exact hG

private theorem smaller_model_of_conjugacy {G : FiniteGrp.{0}} {n k : ℕ} (H : Subgroup G)
    (e : G ⧸ H ≃ Fin n) (hf : Function.Injective (toPermHom G (G ⧸ H)))
    (v : Perm (Fin n)) {z a : G} (hz : IsConj (e.permCongrHom (toPermHom G (G ⧸ H) z)) v)
    (ha : a ∈ normalizer (zpowers z : Set G)) (u : Fin k → G) (hu : ∀ j, (u j)^2 = 1)
    (htop : (zpowers z ⊔ zpowers a) ⊔ (⨆ j, zpowers (u j)) = ⊤) :
    ∃ (b : normalizer (zpowers v : Set (Perm (Fin n)))) (t : Fin k → Invol n),
      Nonempty (G ≃* ↥(moverGroup v b t)) := by
  obtain ⟨c,hc⟩ := isConj_iff.mp hz
  let e' := e.trans c
  let f := e'.permCongrHom.toMonoidHom.comp (toPermHom G (G ⧸ H))
  have hv : f z = v := hc
  have heq : (zpowers z).map f = zpowers v := by rw [MonoidHom.map_zpowers,hv]
  have hb : f a ∈ normalizer (zpowers v : Set (Perm (Fin n))) := heq ▸ le_normalizer_map f
    (show f a ∈ (normalizer (zpowers z : Set G)).map f from ⟨a,ha,rfl⟩)
  let b : normalizer (zpowers v : Set (Perm (Fin n))) := ⟨f a,hb⟩
  let t (j : Fin k) : Invol n := ⟨f (u j),by rw [← map_pow,hu,map_one]⟩
  have him : f.range = moverGroup v b t := by
    rw [← Subgroup.map_top, ← htop, Subgroup.map_sup, Subgroup.map_sup, heq,
      MonoidHom.map_zpowers, Subgroup.map_iSup]
    simp only [MonoidHom.map_zpowers]
    rfl
  exact ⟨b,t,⟨(MonoidHom.ofInjective (e'.permCongrHom.injective.comp hf)).trans
    (MulEquiv.subgroupCongr him)⟩⟩

private theorem coset_faithful {G : FiniteGrp.{0}} [IsSimpleGroup G]
    (H : Subgroup G) (hH : H ≠ ⊤) : Function.Injective (toPermHom G (G ⧸ H)) :=
  (MonoidHom.ker_eq_bot_iff _).mp (H.normalCore_eq_ker.symm.trans
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
      (fun ht => hH (top_le_iff.mp (ht ▸ H.normalCore_le)))))

theorem gWith_nonmaximal_seven_le :
    gWith NonmaximalSeven 2520 ≤ 588 * 10349536 ^ 2 := by
  refine (gWith_seven_mover_cover (k := 2) shift15 NonmaximalSeven ?_).trans
    (Nat.mul_le_mul shift15_normalizer_bound (Nat.pow_le_pow_left order2520_card_involutions_fifteen 2))
  rintro G hG ⟨hSimple, P,M,hlt,hM⟩
  let : IsSimpleGroup G := hSimple
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hs := (seven_count G hG).1
  obtain ⟨z,a,hz,hzp,ha,hN⟩ := order2520_seven_normalizer_generated P hG hs
  obtain ⟨t,u,ht,hu,hgen⟩ := order2520_two_involutions P hG hs M hlt hM
  have h15 := (order2520_strict_seven_overgroup hG P hs M hlt hM).2
  let e := (Finite.equivFin (G ⧸ M)).trans (finCongr (M.index_eq_card.symm.trans h15))
  let f := e.permCongrHom.toMonoidHom.comp (toPermHom G (G ⧸ M))
  have hpow : f z ^ 7 = 1 := by rw [← map_pow, ← hz, pow_orderOf_eq_one, map_one]
  have hf (x : G ⧸ M) : f z (e x) = e (z • x) := by simp [f]
  have hfix : Function.fixedPoints (f z) = {e ((1 : G) : G ⧸ M)} := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    change f z (e y) = e y ↔ e y = e _
    rw [hf, e.injective.eq_iff, e.injective.eq_iff]
    exact coset_fixed_by_normalized_sylow P M hlt.le z hzp y
  have h14 := support_card_fourteen_of_card_fixedPoints_one (Fintype.card_fin 15) (f z)
    (by rw [hfix]; simp)
  let v : Fin 2 → G := ![t,u]
  have hv : ∀ j, (v j)^2 = 1 := by intro j; fin_cases j <;> first | exact ht | exact hu
  have he : (⨆ j, zpowers (v j)) = zpowers t ⊔ zpowers u := by
    apply le_antisymm
    · apply iSup_le
      intro j
      fin_cases j
      · exact le_sup_left
      · exact le_sup_right
    · exact sup_le (le_iSup (fun j => zpowers (v j)) 0) (le_iSup (fun j => zpowers (v j)) 1)
  have ha' : a ∈ normalizer (zpowers z : Set G) := by
    rw [hzp]
    exact ha
  exact smaller_model_of_conjugacy M e (coset_faithful M hM) shift15 (conjugate_shift15 (f z) hpow h14)
    ha' v hv (by rw [hN, he, ← sup_assoc]; exact hgen)

theorem gWith_maximal_small_five_le :
    gWith MaximalSmallFive 2520 ≤ 12348 * 119952692896 := by
  refine (gWith_seven_mover_cover (k := 1) shift21 MaximalSmallFive ?_).trans
    (by simpa only [pow_one] using Nat.mul_le_mul shift21_normalizer_bound invol21_bound)
  rintro G hG ⟨hSimple,h5,P,hmax⟩
  let : IsSimpleGroup G := hSimple
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := normalizer (P : Set G)
  let Q : Sylow 5 G := default
  let M := normalizer (Q : Set G)
  have h21 : M.index = 21 := Q.card_eq_index_normalizer.symm.trans h5
  have hM : M ≠ ⊤ := fun h => by simp [h] at h21
  have h120 : Nat.card M = 120 := by
    have he := M.card_mul_index
    rw [h21,hG] at he
    omega
  have hs := (seven_count G hG).1
  have hN : Nat.card N = 21 := by
    have he := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hs, hG] at he
    omega
  obtain ⟨z,a,hz,hzp,ha,hza⟩ := order2520_seven_normalizer_generated P hG hs
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; decide)
  have htN : t ∉ N := fun h => (by decide : ¬2 ∣ 21) (hN ▸ ht ▸ N.orderOf_dvd_natCard h)
  have hmax' : IsCoatom N := hmax
  have hgen : N ⊔ zpowers t = ⊤ := hmax'.2 _ (lt_of_le_of_ne le_sup_left fun h => htN (by
    rw [h]
    exact (show zpowers t ≤ N ⊔ zpowers t from le_sup_right) (mem_zpowers t)))
  let e := (Finite.equivFin (G ⧸ M)).trans (finCongr (M.index_eq_card.symm.trans h21))
  let f := e.permCongrHom.toMonoidHom.comp (toPermHom G (G ⧸ M))
  have hpow : f z ^ 7 = 1 := by rw [← map_pow, ← hz,pow_orderOf_eq_one,map_one]
  have hfix (x : G ⧸ M) : z • x ≠ x := by
    induction x using Quotient.inductionOn' with
    | _ g =>
      intro h
      have hv : g⁻¹*z*g ∈ M := by simpa [mul_assoc] using QuotientGroup.eq.mp h.symm
      have ho : orderOf (g⁻¹*z*g) = 7 := by simpa [MulAut.conj_apply,mul_assoc] using
        (((MulAut.conj g⁻¹).orderOf_eq z).trans hz)
      exact (by decide : ¬7 ∣ 120) (h120 ▸ ho ▸ M.orderOf_dvd_natCard hv)
  have hsup : (f z).support = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact Perm.mem_support.mpr fun hh => hfix y (e.injective (by simpa [f] using hh))
  have ha' : a ∈ normalizer (zpowers z : Set G) := by
    rw [hzp]
    exact ha
  exact smaller_model_of_conjugacy M e (coset_faithful M hM) shift21
    (conjugate_shift21 (f z) hpow (by rw [hsup,card_univ,Fintype.card_fin])) ha'
    (fun _ : Fin 1 => t) (fun _ => ht ▸ pow_orderOf_eq_one _) (by rw [hza,iSup_const]; exact hgen)

end Erdos1160.Order2520

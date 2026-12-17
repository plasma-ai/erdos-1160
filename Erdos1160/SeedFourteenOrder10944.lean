module

public import Erdos1160.Order10944MarkCount
import Erdos1160.Order10944Generators
public import Erdos1160.SeedFourteenUncommonProperRows

public section

open Equiv Subgroup Finset

namespace Erdos1160.Order10944

local instance seedFourteenOrder10944Prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem nonsolvable_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 10944) : ¬ Group.IsSolvable G := by
  intro hs
  let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hs)
  have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
  rw [hG] at hp
  have h := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 10944)
  omega

private theorem generator (G : FiniteGrp.{0}) (P : Sylow 19 G) (hP : Nat.card P = 19) :
    ∃ z : G, orderOf z = 19 ∧ zpowers z = P.toSubgroup := by
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 19 (by rw [hP])
  have ho : orderOf (z : G) = 19 := (Subgroup.orderOf_coe z).trans hz
  exact ⟨z, ho, eq_of_le_of_card_ge (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers, ho, hP])⟩

private theorem exists_template (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 10944) :
    ∃ s : Ambient, orderOf s = 19 ∧ s.cycleType = Multiset.replicate 3 19 := by
  obtain ⟨ρ, hρ, hfree⟩ := exists_free_action G hG
  let P : Sylow 19 G := default
  obtain ⟨hP, _⟩ := exists_marks G hG (nonsolvable_simple G hG) P
  obtain ⟨z, hz, _⟩ := generator G P hP
  have hs := (orderOf_injective ρ hρ z).trans hz
  exact ⟨ρ z, hs, cycle_type (ρ z) hs (hfree z hz)⟩

private theorem model_cover (s : Ambient) (hst : s.cycleType = Multiset.replicate 3 19)
    (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 10944) :
    ∃ c : Code s, Nonempty (G ≃* ↥(zpowers s ⊔ zpowers c.2.val)) := by
  obtain ⟨ρ, hρ, hfree⟩ := exists_free_action G hG
  let P : Sylow 19 G := default
  obtain ⟨hP, u, t, hu, hn, ht, hgen⟩ := exists_marks G hG (nonsolvable_simple G hG) P
  obtain ⟨z, hz, hzp⟩ := generator G P hP
  have hs := (orderOf_injective ρ hρ z).trans hz
  obtain ⟨g, hg⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    ((cycle_type (ρ z) hs (hfree z hz)).trans hst.symm))
  let f := (MulAut.conj g).toMonoidHom.comp ρ
  have hf : Function.Injective f := (MulAut.conj g).injective.comp hρ
  have he : f z = s := hg
  have hnew (a : G) (ha : orderOf a = 19) (x : Fin 57) : f a x ≠ x := by
    intro hx
    apply hfree a ha (g.symm x)
    apply g.injective
    change g (ρ a (g.symm x)) = x at hx
    simpa only [Equiv.apply_symm_apply] using hx
  have hmap : P.toSubgroup.map f = zpowers s := by rw [← hzp, MonoidHom.map_zpowers, he]
  have huN : f u ∈ Normalizer s := by
    change f u ∈ normalizer (zpowers s : Set Ambient)
    rw [← hmap]
    exact le_normalizer_map f (mem_map_of_mem _ hn)
  let v : Three s := ⟨⟨f u, huN⟩, (orderOf_injective f hf _).trans hu, fixed_three_le G f hf hnew P hP u hu hn⟩
  have ht' : f t ∈ centralizer ({v.val.val} : Set Ambient) := by
    apply mem_centralizer_singleton_iff.mpr
    change f t * f u = f u * f t
    rw [← map_mul, ← map_mul, mem_centralizer_singleton_iff.mp ht]
  let c : Code s := ⟨v, ⟨f t, ht'⟩⟩
  have hm := congrArg (Subgroup.map f) hgen
  change (P.toSubgroup ⊔ zpowers t).map f = (⊤ : Subgroup G).map f at hm
  rw [Subgroup.map_sup, hmap, MonoidHom.map_zpowers, ← MonoidHom.range_eq_map] at hm
  exact ⟨c, ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hm.symm)⟩⟩

theorem simple_le : gWith (fun G => IsSimpleGroup G) 10944 ≤ 104732873507076919482061651968000 := by
  classical
  by_cases h : ∃ s : Ambient, orderOf s = 19 ∧ s.cycleType = Multiset.replicate 3 19
  · obtain ⟨s, hs, hst⟩ := h
    let model (c : Code s) := cls (FiniteGrp.of ↥(zpowers s ⊔ zpowers c.2.val))
    have hc : classesWith (fun G => IsSimpleGroup G) 10944 ⊆ Set.range model := by
      rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
      let : IsSimpleGroup G := hi
      obtain ⟨c, he⟩ := model_cover s hst G hG
      exact ⟨c, ((cls_eq_iff G _).mpr he).symm⟩
    exact (Set.ncard_le_ncard hc (Set.finite_range _)).trans
      ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans (code_card s hs hst))
  · have hz : {G : FiniteGrp.{0} | Nat.card G = 10944 ∧ IsSimpleGroup G} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro G ⟨hG, hi⟩
      let : IsSimpleGroup G := hi
      exact h (exists_template G hG)
    simp [gWith, hz]

end Erdos1160.Order10944

namespace Erdos1160.SeedFourteen

theorem nonsolvable_le_10944 :
    gWith (fun G => ¬ Group.IsSolvable G) 10944 ≤ 104732873507076919482061651968000 :=
  nonsolvable_le_simple_10944.trans Order10944.simple_le

end Erdos1160.SeedFourteen

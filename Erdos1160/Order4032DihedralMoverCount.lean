module

public import Erdos1160.DihedralFourteenActionModels
public import Erdos1160.Order4032InvolutionMovers
public import Erdos1160.TwicePrimeModels
import all Erdos1160.Order2520MoverGeneration
import all Erdos1160.Order1980Simple

/-!
# A marked dihedral normalizer and one involution on 28 points
-/

@[expose] public section

open Equiv Subgroup MulAction Erdos1160.DihedralFourteenModels

namespace Erdos1160.Order4032

/-- A degree at most 28 is sufficient since permutations extend by fixing
the extra points. -/
def SmallFaithfulAction (G : Type*) [Group G] : Prop :=
  ∃ n ≤ 28, ∃ f : G →* Perm (Fin n), Function.Injective f

/-- The dihedral subgroup is maximal and the ambient group acts faithfully
on at most 28 points. -/
def HasMaximalDihedralMover (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ SmallFaithfulAction G ∧
    ∃ H : Subgroup G, IsCoatom H ∧ Nonempty (DihedralGroup 7 ≃* H)

private theorem exists_model_and_mover (G : FiniteGrp.{0}) (hG : HasMaximalDihedralMover G) :
    ∃ (s : Shape) (t : Involution), Nonempty (G ≃* ↥(model s ⊔ zpowers t.val)) := by
  classical
  obtain ⟨hs, ⟨n, hn, ρ, hρ⟩, H, hH, ⟨b⟩⟩ := hG
  let : IsSimpleGroup G := hs
  let j := Fin.castLEEmb hn
  let f := (Perm.viaEmbeddingHom j).comp ρ
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective j).comp hρ
  let v := (f.comp H.subtype).comp b.toMonoidHom
  have hv : v.range = H.map f := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨b x, (b x).property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨b.symm ⟨x,hx⟩, by change f (b (b.symm ⟨x,hx⟩)) = f x; rw [b.apply_symm_apply]⟩
  obtain ⟨s, e, he⟩ := exists_model v
  let F := e.permCongrHom.toMonoidHom.comp f
  have hF : Function.Injective F := e.permCongrHom.injective.comp hf
  have hmodel : H.map F = model s := by
    rw [hv, Subgroup.map_map] at he
    exact he
  let a := b (DihedralGroup.sr 0)
  have ha : orderOf (a : G) = 2 := (Subgroup.orderOf_coe a).trans
    ((b.orderOf_eq _).trans (DihedralGroup.orderOf_sr _))
  obtain ⟨u, hu, hout⟩ := Order2520.exists_involution_outside H hH.1 (a : G) ha
  have hgen : H ⊔ zpowers u = ⊤ := hH.2 _ (lt_of_le_of_ne le_sup_left fun h => hout (by
    rw [h]
    exact (show zpowers u ≤ H ⊔ zpowers u from le_sup_right) (mem_zpowers u)))
  let t : Involution := ⟨F u, by rw [← map_pow, ← hu, pow_orderOf_eq_one, map_one]⟩
  have hr : F.range = model s ⊔ zpowers t.val := by
    rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, hmodel, MonoidHom.map_zpowers]
  exact ⟨s, t, ⟨(MonoidHom.ofInjective hF).trans (MulEquiv.subgroupCongr hr)⟩⟩

/-- The normalizer mark chooses one of 53 subgroups. One further involution
generates the simple ambient group. -/
theorem gWith_maximal_dihedral_mover_le (n : ℕ) :
    gWith HasMaximalDihedralMover n ≤ 922797700471728512 := by
  classical
  let f (z : Shape × Involution) := cls (FiniteGrp.of ↥(model z.1 ⊔ zpowers z.2.val))
  have hcov : classesWith HasMaximalDihedralMover n ⊆ Set.range f := by
    rintro _ ⟨G, ⟨_, h⟩, rfl⟩
    obtain ⟨s,t,he⟩ := exists_model_and_mover G h
    exact ⟨⟨s,t⟩, ((cls_eq_iff G _).mpr he).symm⟩
  calc
    _ ≤ (Set.range f).ncard := Set.ncard_le_ncard hcov (Set.finite_range _)
    _ ≤ Nat.card (Shape × Involution) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = Nat.card Shape * Nat.card Involution := Nat.card_prod _ _
    _ ≤ _ := by rw [card_shapes]; exact Nat.mul_le_mul_left _ card_involution_le

/-- The cyclic order-fourteen case contradicts transfer for the Sylow seven,
so maximality and the normalizer cardinal suffice. -/
theorem hasMaximalDihedralMover_of_sylow (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 4032) (ha : SmallFaithfulAction G) (P : Sylow 7 G)
    (hM : IsCoatom (normalizer (P : Set G))) (hN : Nat.card (normalizer (P : Set G)) = 14) :
    HasMaximalDihedralMover G := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let N := normalizer (P : Set G)
  obtain ⟨hp, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 576) hG (by decide)
  rcases order_twice_prime_models Nat.prime_seven (by decide) N hN with e | e
  · exfalso
    apply noncentral_sylow_normalizer_of_simple P (by omega) (by omega)
    intro g hg
    apply mem_centralizer_iff.mpr
    intro a ha
    let x : N := ⟨a,P.le_normalizer ha⟩
    let y : N := ⟨g,hg⟩
    let f := Classical.choice e
    have h : x * y = y * x := f.injective (by
      simp only [map_mul]
      exact mul_comm _ _)
    exact congrArg Subtype.val h
  · exact ⟨inferInstance, ha, N, hM, ⟨(Classical.choice e).symm⟩⟩

end Erdos1160.Order4032

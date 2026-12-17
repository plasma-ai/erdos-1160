module

public import Erdos1160.Order25920FortyModel
public import Erdos1160.Order25920Generators
public import Erdos1160.Order25920SmallDegree
import all Erdos1160.SylowIncidenceCosets

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order25920

def ordinaryPointCount : Fin 7 → ℕ := ![17,19,23,26,29,31,35]

def ActorModel (R : Type) [Group R] (G : FiniteGrp.{0}) : Prop :=
  SmallModel R G ∨ (∃ i, OrdinaryModel R (ordinaryPointCount i) G) ∨
    ((¬ Nonempty (R ≃* ElementaryActor)) ∧ MarkedModel R 39 G)

variable {G : FiniteGrp.{0}} [IsSimpleGroup G]

private theorem small_coset_model (P : Subgroup G) {R : Type} [Group R] (u : R ≃* P)
    (H : Subgroup G) (proper : H ≠ ⊤) (size : H.index ≤ 16)
    (x y : G) (hx : orderOf x = 5) (hy : orderOf y = 5)
    (gen : (P ⊔ zpowers x) ⊔ zpowers y = ⊤) : SmallModel R G := by
  let V := G ⧸ H
  let : FaithfulSMul G V := coset_faithful H proper
  let W := Fin (16-H.index)
  let e : V ⊕ W ≃ Fin 16 := (Finite.equivFin _).trans (finCongr (by
    rw [Nat.card_sum,Nat.card_fin]
    change H.index + (16 - H.index) = 16
    omega))
  let f := (toPermHom G V).prod (1 : G →* Perm W)
  have hi : Function.Injective f := fun _ _ he => toPerm_injective (congrArg Prod.fst he)
  let j := e.permCongrHom.toMonoidHom.comp ((Perm.sumCongrHom V W).comp f)
  exact small_model_of_action P u j (e.permCongrHom.injective.comp (Perm.sumCongrHom_injective.comp hi))
    x y hx hy gen

local instance order25920ModelCoverPrime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem order25920_models (hG : Nat.card G = 25920) :
    MarkedModel ElementaryActor 6 G ∨
      ∃ P : Sylow 3 G, Nat.card P = 81 ∧ ∀ (R : FiniteGrp.{0}), (R ≃* P) → ActorModel R G := by
  classical
  let P : Sylow 3 G := default
  have hp : Nat.card P = 81 := by rw [P.card_eq_multiplicity,hG]; decide +kernel
  obtain ⟨x,hx,gen | ⟨H,proper,idx,y,hy,gen⟩⟩ := sylow_five_generation hG P
  swap
  · exact Or.inr ⟨P,hp,fun _ u => Or.inl (small_coset_model P.toSubgroup u H proper idx x y hx hy gen)⟩
  by_cases small : ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ 16
  · obtain ⟨H,proper,idx⟩ := small
    exact Or.inr ⟨P,hp,fun _ u => Or.inl (small_coset_model P.toSubgroup u H proper idx x x hx hx
      (by rw [gen,top_sup_eq]))⟩
  obtain ⟨H,proper,le⟩ := exists_small_index hG
  by_cases med : ∃ K : Subgroup G, K ≠ ⊤ ∧ K.index < 40
  · obtain ⟨K,pk,lt⟩ := med
    have gt : 16 < K.index := Nat.lt_of_not_ge (fun h => small ⟨K,pk,h⟩)
    have dvd : K.index ∣ 25920 := hG ▸ K.index_dvd_card
    have cert : ∀ n ∈ (25920 : ℕ).divisors, 16 < n → n < 40 →
        ∃ i : Fin 7, n = ordinaryPointCount i + 1 := by decide +kernel
    obtain ⟨i,di⟩ := cert _ (Nat.mem_divisors.mpr ⟨dvd,by decide⟩) gt lt
    let V := G ⧸ K
    let : FaithfulSMul G V := coset_faithful K pk
    exact Or.inr ⟨P,hp,fun _ u => Or.inr (Or.inl ⟨i,
      ordinary_model_of_action P.toSubgroup u (toPermHom G V) toPerm_injective (exists_smul_eq G) di x hx gen⟩)⟩
  have large (K : Subgroup G) (pk : K ≠ ⊤) : 40 ≤ K.index := Nat.le_of_not_gt fun lt => med ⟨K,pk,lt⟩
  have idx := le.antisymm (large H proper)
  by_cases isE : Nonempty (P ≃* ElementaryActor)
  · exact Or.inl (elementary_marked_model hG large H idx P isE.some x hx gen)
  let V := G ⧸ H
  have hV : Nat.card V = 40 := idx
  have cover : OrbitCover (toPermHom P V) (39+1) := by simpa only [hV] using orbitCover_of_card (toPermHom P V)
  exact Or.inr ⟨P,hp,fun _ u => Or.inr (Or.inr ⟨fun ⟨e⟩ => isE ⟨u.symm.trans e⟩,
    forty_model hG hV P u cover x hx gen⟩)⟩

end Erdos1160.Order25920

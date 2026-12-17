module

public import Erdos1160.Order25920ModelConstruction
public import Erdos1160.ElementarySylowOrbits
public import Erdos1160.SylowFortyAction

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order25920

abbrev ElementaryActor := Multiplicative (Fin 4 → ZMod 3)

variable {G : FiniteGrp.{0}} [IsSimpleGroup G]
variable {V : Type} [Finite V] [MulAction G V] [IsPretransitive G V]

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem forty_faithful (card : Nat.card V = 40) :
    Function.Injective (toPermHom G V) := by
  let f := toPermHom G V
  apply f.ker_eq_bot_iff.mp
  refine (Subgroup.Normal.eq_bot_or_eq_top f.ker).resolve_right fun top => ?_
  let : Nontrivial V := (Finite.one_lt_card_iff_nontrivial).mp (by rw [card]; decide)
  obtain ⟨a,b,ne⟩ := exists_pair_ne V
  obtain ⟨g,hg⟩ := exists_smul_eq G a b
  have one : f g = 1 := show g ∈ f.ker from top ▸ mem_top _
  exact ne ((congrArg (fun z : Perm V => z a) one).symm.trans hg)

omit [IsSimpleGroup G] [Finite V] in
private theorem five_moves_all (hG : Nat.card G = 25920) (card : Nat.card V = 40)
    (x : G) (hx : orderOf x = 5) (y : V) : x • y ≠ y := by
  intro hy
  let K := stabilizer G y
  have h := K.card_mul_index
  have i : K.index = 40 := (index_stabilizer_of_transitive G y).trans card
  rw [i,hG] at h
  have hc : Nat.card K = 648 := by omega
  let z : K := ⟨x,hy⟩
  have hz := orderOf_dvd_natCard z
  rw [← orderOf_injective K.subtype Subtype.val_injective z,hc] at hz
  change orderOf x ∣ 648 at hz
  rw [hx] at hz
  exact (by decide : ¬5 ∣ 648) hz

theorem forty_model {R : Type} [Group R] (hG : Nat.card G = 25920)
    (card : Nat.card V = 40) (P : Sylow 3 G) (u : R ≃* P) {k : ℕ}
    (cover : OrbitCover (toPermHom P V) (k+1))
    (v : G) (hv : orderOf v = 5) (gen : P.toSubgroup ⊔ zpowers v = ⊤) : MarkedModel R k G := by
  obtain ⟨x,fix⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card V (by rw [card]; decide)
  exact marked_model_of_action P.toSubgroup u x (toPermHom G V) (forty_faithful card)
    (exists_smul_eq G x) fix cover card v hv (five_moves_all hG card v hv) gen

private theorem elementary_forty_model (hG : Nat.card G = 25920)
    (card : Nat.card V = 40) (large : ∀ H : Subgroup G, H ≠ ⊤ → 40 ≤ H.index)
    (has : ∀ v : V, ∃ S : Sylow 3 G, S.toSubgroup ≤ stabilizer G v)
    (unique : ∀ (S : Sylow 3 G) (v w : V), S.toSubgroup ≤ stabilizer G v →
      S.toSubgroup ≤ stabilizer G w → v = w)
    (P : Sylow 3 G) (u : P ≃* ElementaryActor)
    (v : G) (hv : orderOf v = 5) (gen : P.toSubgroup ⊔ zpowers v = ⊤) :
    MarkedModel ElementaryActor 6 G := by
  have comm (S : Sylow 3 G) : IsMulCommutative S := by
    let e := (S.equiv P).trans u
    exact ⟨⟨fun a b => e.injective (by rw [map_mul,map_mul,mul_comm])⟩⟩
  have exp : ∀ z : ElementaryActor, z ^ 3 = 1 := by decide +kernel
  have cube (z : P.toSubgroup) : z ^ 3 = 1 := u.injective (by rw [map_pow,map_one,exp])
  exact forty_model hG card P u.symm (orbitCover_of_card_orbits
    (elementary_sylow_seven_orbits hG card large comm has unique P cube)) v hv gen

theorem elementary_marked_model (hG : Nat.card G = 25920)
    (large : ∀ H : Subgroup G, H ≠ ⊤ → 40 ≤ H.index)
    (H : Subgroup G) (idx : H.index = 40) (P : Sylow 3 G) (u : P ≃* ElementaryActor)
    (v : G) (hv : orderOf v = 5) (gen : P.toSubgroup ⊔ zpowers v = ⊤) :
    MarkedModel ElementaryActor 6 G := by
  have hp : Nat.card P = 81 := by rw [P.card_eq_multiplicity,hG]; decide +kernel
  have proper : normalizer (P : Set G) ≠ ⊤ := by
    intro eq
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp eq
    rcases Subgroup.Normal.eq_bot_or_eq_top P.toSubgroup with b | t
    · rw [b,card_bot] at hp; contradiction
    · rw [t,card_top,hG] at hp; contradiction
  have ge := large _ proper
  rw [← P.card_eq_index_normalizer] at ge
  rcases ge.eq_or_lt with eq | gt
  · have fixed (S Q : Sylow 3 G) : S.toSubgroup ≤ stabilizer G Q ↔ Q = S := by
      constructor
      · intro h
        have hm : Q ∈ fixedPoints S (Sylow 3 G) := fun g => h g.property
        exact Sylow.ext (S.is_maximal' Q.isPGroup' (S.isPGroup'.sylow_mem_fixedPoints_iff.mp hm))
      · intro he
        rw [he,S.stabilizer_eq_normalizer]
        exact le_normalizer
    exact elementary_forty_model hG eq.symm large (fun Q => ⟨Q,(fixed Q Q).mpr rfl⟩)
      (fun S _ _ a b => ((fixed S _).mp a).trans ((fixed S _).mp b).symm) P u v hv gen
  · let V := G ⧸ H
    have card : Nat.card V = 40 := idx
    obtain ⟨has,unique⟩ := forty_action_local_flags hG card gt
    exact elementary_forty_model hG card large has unique P u v hv gen

end Erdos1160.Order25920

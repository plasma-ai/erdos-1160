module

public import Erdos1160.Order24864CommutingMover
public import Erdos1160.Order24864FixedModel
import all Erdos1160.Order3960RadicalQuotients

/-! # The common marked permutation model for simple groups of order 24864 -/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order24864

noncomputable def markedPrime : Subgroup (Perm BlockPoints) :=
  Subgroup.closure (Set.range (fun a : Coord => blockEquiv.permCongr (shift a)))

set_option maxRecDepth 4096 in
theorem exists_simple_cover (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 24864) :
    ∃ s : Perm BlockPoints, IsPairMover (![1,0,3,2]) s ∧
      Nonempty (G ≃* ↥(markedPrime ⊔ zpowers s)) := by
  classical
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hp : Nat.Prime 24864 := hg ▸ IsSimpleGroup.prime_card
    have hh := (Nat.dvd_prime hp).mp (show 2 ∣ 24864 by decide)
    omega
  let X := Sylow 37 G
  let P : X := default
  obtain ⟨hP,hX,_⟩ := sylow_data hg hns P
  obtain ⟨t,w,ht,htP,hinv,ht4,hw,hfree,hcomm,hprod⟩ := exists_commuting_mover hg hns P
  have hinv' (a : P) (Q : X) : t • (a • Q) = a⁻¹ • (t • Q) := by
    change t • ((a : G) • Q) = (a : G)⁻¹ • (t • Q)
    rw [← mul_smul, ← mul_smul, mul_inv_eq_iff_eq_mul.mp (hinv a a.property)]
  have htwP : t • (w • P) = w • P := by
    rw [← mul_smul, hcomm.eq, mul_smul, htP]
  obtain ⟨j,e,hbase,hother,hshift,hmirror⟩ := exists_prime_chart P hP hX t htP ht4 hinv'
    (w • P) htwP (hfree P)
  let E := e.symm.trans blockEquiv
  let F := E.permCongrHom.toMonoidHom.comp (toPermHom G X)
  have hi : Function.Injective F := E.permCongrHom.injective.comp
    (injective_sylow_action_of_simple (by rw [hX]; decide))
  have hE (u : RotPoints) : E (e u) = blockEquiv u := by simp [E]
  have hmove (g : G) (x : X) : F g (E x) = E (g • x) := by simp [F]
  have hshiftF (a : Coord) : F ((j a : P) : G) = blockEquiv.permCongr (shift a) := by
    ext1 v
    obtain ⟨u,rfl⟩ := blockEquiv.surjective v
    rw [← hE u, hmove, show (j a : G) • e u = e (shift a u) from (hshift a u).symm, hE, hE]
    simp
  have hmirrorF (v : BlockPoints) : F t v = flip v := by
    obtain ⟨u,rfl⟩ := blockEquiv.surjective v
    rw [← hE u, hmove, ← hmirror, hE, hE, blockEquiv_mirror]
  have hgen := sup_mover_eq_top hg P hP w (fun h => hfree P (Sylow.smul_eq_iff_mem_normalizer.mpr h))
  have hset : Set.range (fun a : Coord => blockEquiv.permCongr (shift a)) = (P.toSubgroup.map F : Set _) := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨j a,(j a).property,hshiftF a⟩
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨a,ha⟩ := j.surjective ⟨g,hg⟩
      exact ⟨a,(hshiftF a).symm.trans (congrArg F (congrArg Subtype.val ha))⟩
  have hmap : P.toSubgroup.map F = markedPrime := by rw [markedPrime, hset, Subgroup.closure_eq]
  have himage : F.range = markedPrime ⊔ zpowers (F w) := by
    rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, MonoidHom.map_zpowers, hmap]
  have hw2 : F w ^ 2 = 1 := by rw [← map_pow, ← hw, pow_orderOf_eq_one, map_one]
  have hf (x : BlockPoints) : F w x ≠ x := by
    obtain ⟨u,rfl⟩ := E.surjective x
    rw [hmove]
    exact fun h => hfree u (E.injective h)
  have hc (x : BlockPoints) : F w (flip x) = flip (F w x) := by
    rw [← hmirrorF, ← hmirrorF]
    exact congrArg (fun q : Perm BlockPoints => q x) (hcomm.map F).eq.symm
  have hm : F w (.inl 0) = .inl 1 := by
    rw [← blockEquiv_base, ← hE, hmove, hbase, ← hother, hE, blockEquiv_other]
  have hcounts : Nat.card (Function.fixedPoints (fun x => F w (flip x))) = Nat.card (fixedBy X (w*t)) := by
    apply Nat.card_congr
    apply Equiv.symm
    apply E.subtypeEquiv
    intro u
    change (w*t) • u = u ↔ F w (flip (E u)) = E u
    rw [← hmirrorF, hmove, hmove, mul_smul, E.injective.eq_iff]
  exact ⟨F w, ⟨hw2,hf,hc,left_action_of_swap _ hw2 hf hc hm,hcounts ▸ hprod⟩,
    ⟨(MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr himage)⟩⟩

end Erdos1160.Order24864

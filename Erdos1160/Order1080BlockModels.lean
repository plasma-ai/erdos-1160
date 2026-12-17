module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.IndexNormal

/-!
# Stabilizer models preserving two blocks at order 1080

A stabilizer preserving blocks of sizes six and three contains a Sylow three
subgroup of the block-preserving group. Conjugate that Sylow subgroup to a
fixed one. Two further elements then suffice to generate the stabilizer.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- The permutations acting separately on the six-point and three-point blocks. -/
def order1080_block_embedding : Perm (Fin 6) × Perm (Fin 3) →* Perm (Fin 9) :=
  (finSumFinEquiv : Fin 6 ⊕ Fin 3 ≃ Fin 9).permCongrHom.toMonoidHom.comp
    (Perm.sumCongrHom (Fin 6) (Fin 3))

/-- The standard block-preserving permutation group on nine points. -/
abbrev order1080_block_range : Subgroup (Perm (Fin 9)) :=
  order1080_block_embedding.range

private theorem order1080_block_card : Nat.card order1080_block_range = 4320 := by
  have hinj : Function.Injective order1080_block_embedding :=
    (finSumFinEquiv : Fin 6 ⊕ Fin 3 ≃ Fin 9).permCongrHom.injective.comp
      Perm.sumCongrHom_injective
  rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_prod,
    Nat.card_perm, Nat.card_perm, Nat.card_fin, Nat.card_fin]
  decide

private theorem order1080_generate_over_index_four {G : Type*} [Group G] [Finite G]
    (P : Subgroup G) (hP : P.index = 4) :
    ∃ x y : G, P ⊔ zpowers x ⊔ zpowers y = ⊤ := by
  classical
  have hPtop : P ≠ ⊤ := fun h => by
    rw [h, index_top] at hP
    contradiction
  obtain ⟨x, hx⟩ : ∃ x : G, x ∉ P := by
    by_contra! h
    exact hPtop (eq_top_iff.mpr fun x _ => h x)
  let K := P ⊔ zpowers x
  have hxK : x ∈ K := (le_sup_right : zpowers x ≤ K) (mem_zpowers x)
  have hPK : P < K := lt_of_le_of_ne le_sup_left fun h => hx (by simpa only [h] using hxK)
  by_cases hKt : K = ⊤
  · exact ⟨x, 1, by change K ⊔ zpowers (1 : G) = ⊤; rw [hKt, top_sup_eq]⟩
  have hKd : K.index ∣ 4 := hP ▸ index_dvd_of_le hPK.le
  have hKne1 : K.index ≠ 1 := fun h => hKt (index_eq_one.mp h)
  have hKne4 : K.index ≠ 4 := fun h =>
    hPK.ne (eq_of_index_dvd_index hPK.le (hP.trans h.symm).dvd)
  have hKidx : K.index = 2 := by
    have hcases : ∀ n : Fin 5, n.val ∣ 4 → n.val ≠ 1 → n.val ≠ 4 → n.val = 2 := by
      decide +kernel
    exact hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hKd)⟩ hKd hKne1 hKne4
  obtain ⟨y, hy⟩ : ∃ y : G, y ∉ K := by
    by_contra! h
    exact hKt (eq_top_iff.mpr fun y _ => h y)
  have hyK : y ∈ K ⊔ zpowers y := (le_sup_right : zpowers y ≤ K ⊔ zpowers y) (mem_zpowers y)
  have hKlt : K < K ⊔ zpowers y := lt_of_le_of_ne le_sup_left fun h =>
    hy (h.symm ▸ hyK)
  have hcoat : IsCoatom K := isCoatom_of_index_prime (by rw [hKidx]; exact Nat.prime_two)
  exact ⟨x, y, hcoat.2 _ hKlt⟩

/-- Two permutations in the block group suffice to code a conjugacy representative. -/
theorem exists_order1080_intransitive_models
    (hblocks : ∀ H : Subgroup (Perm (Fin 9)), Nat.card H = 108 →
      (¬ MulAction.IsPretransitive H (Fin 9)) →
      ∃ z : Perm (Fin 9), H.map (MulAut.conj z).toMonoidHom ≤ order1080_block_range) :
    ∃ (I : Type) (_ : Finite I) (J : I → Subgroup (Perm (Fin 9))),
      Nat.card I ≤ 4320 ^ 2 ∧ (∀ i, Nat.card (J i) = 108) ∧
        ∀ H : Subgroup (Perm (Fin 9)), Nat.card H = 108 →
          (¬ MulAction.IsPretransitive H (Fin 9)) →
          ∃ (i : I) (z : Perm (Fin 9)), H.map (MulAut.conj z).toMonoidHom = J i := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := order1080_block_range
  let R : Sylow 3 A := default
  let model (c : A × A) : Subgroup (Perm (Fin 9)) :=
    (R.toSubgroup ⊔ zpowers c.1 ⊔ zpowers c.2).map A.subtype
  let I := {c : A × A // Nat.card (model c) = 108}
  refine ⟨I, inferInstance, fun i => model i.val, ?_, fun i => i.property, ?_⟩
  · have h := Finite.card_subtype_le (fun c : A × A => Nat.card (model c) = 108)
    rwa [Nat.card_prod, show Nat.card A = 4320 from order1080_block_card, ← pow_two] at h
  intro H hH htrans
  obtain ⟨w, hw⟩ := hblocks H hH htrans
  let C := H.map (MulAut.conj w).toMonoidHom
  have hCA : C ≤ A := hw
  let K := C.subgroupOf A
  have hK : Nat.card K = 108 := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hCA).toEquiv,
      card_map_of_injective (MulAut.conj w).injective, hH]
  let P : Sylow 3 K := default
  obtain ⟨hP, hPi⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 4) hK (by decide)
  let U := P.toSubgroup.map K.subtype
  have hU : Nat.card U = 27 := (card_map_of_injective K.subtype_injective).trans hP
  have hUi : U.index = 160 := by
    have he := U.card_mul_index
    rw [hU, show Nat.card A = 4320 from order1080_block_card] at he
    omega
  let Q : Sylow 3 A := (P.isPGroup'.map K.subtype).toSylow (by rw [hUi]; decide)
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A Q R
  let f := (MulAut.conj a).toMonoidHom.comp K.subtype
  have hPmap : P.toSubgroup.map f = R.toSubgroup := by
    change P.toSubgroup.map ((MulAut.conj a).toMonoidHom.comp K.subtype) = R.toSubgroup
    rw [← map_map]
    exact congrArg (fun S : Sylow 3 A => S.toSubgroup) ha
  obtain ⟨x, y, hgen⟩ := order1080_generate_over_index_four P.toSubgroup hPi
  have hfgen : R.toSubgroup ⊔ zpowers (f x) ⊔ zpowers (f y) = f.range := by
    have he := congrArg (fun L : Subgroup K => L.map f) hgen
    rwa [Subgroup.map_sup, Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers, Subgroup.map_top, hPmap] at he
  have hcomp :
      A.subtype.comp (MulAut.conj a).toMonoidHom =
        (MulAut.conj (a : Perm (Fin 9))).toMonoidHom.comp A.subtype := by
    apply MonoidHom.ext
    intro b
    simp [MulAut.conj_apply]
  let z : Perm (Fin 9) := (a : Perm (Fin 9)) * w
  have hz :
      (MulAut.conj (a : Perm (Fin 9))).toMonoidHom.comp (MulAut.conj w).toMonoidHom =
        (MulAut.conj z).toMonoidHom := by
    apply MonoidHom.ext
    intro b
    simp [z, MulAut.conj_apply, mul_assoc]
  have hp : model (f x, f y) = H.map (MulAut.conj z).toMonoidHom := by
    change (R.toSubgroup ⊔ zpowers (f x) ⊔ zpowers (f y)).map A.subtype = _
    rw [hfgen, show f.range = K.map (MulAut.conj a).toMonoidHom by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]]
    rw [map_map, hcomp, ← map_map, show K.map A.subtype = C from map_subgroupOf_eq_of_le hCA]
    rw [show C = H.map (MulAut.conj w).toMonoidHom from rfl, map_map, hz]
  have hcard : Nat.card (model (f x, f y)) = 108 := by
    rw [hp, card_map_of_injective (MulAut.conj z).injective, hH]
  exact ⟨⟨(f x, f y), hcard⟩, z, hp.symm⟩

end Erdos1160

/--
info: 'Erdos1160.exists_order1080_intransitive_models' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order1080_intransitive_models

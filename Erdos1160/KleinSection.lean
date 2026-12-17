module

public import Erdos1160.KleinClassCount

/-!
# The involution section for a Sylow subgroup of order four

Let K be the normal odd complement in the centralizer of t. Write h for
the index of the centralizer of the Sylow subgroup in that centralizer.
Exactly 2h² ordered pairs of involutions have product in tK.
-/

@[expose] public section

open Subgroup Finset
open scoped IsMulCommutative

namespace Erdos1160.Klein

variable {G : Type} [Group G]

structure Section (P : Sylow 2 G) (t : G) (K : Subgroup G) (h : ℕ) : Prop where
  card : Nat.card P = 4
  mem : t ∈ P
  order : orderOf t = 2
  involutions : ∀ a : P, a ≠ 1 → orderOf a = 2
  fusion : ∀ a b : G, orderOf a = 2 → orderOf b = 2 → IsConj a b
  centralizer_card : Nat.card (centralizer ({t} : Set G)) = 4 * Nat.card K
  odd : ¬ 2 ∣ Nat.card K
  complement : ∀ x : G, x ∈ K ↔ x ∈ centralizer ({t} : Set G) ∧ ¬ 2 ∣ orderOf x
  divides : h ∣ Nat.card K
  trivial : (K ⊓ centralizer (P : Set G)) = ⊥ → h = Nat.card K

variable [Fintype G] [Fact (Nat.Prime 2)]

theorem exists_section [IsSimpleGroup G] (P : Sylow 2 G) (hP : Nat.card P = 4)
    (hi : 1 < P.index) :
    ∃ (t : G) (K : Subgroup G) (h : ℕ), Section P t K h ∧
      ∃ _ : Fintype K, ∑ k : K, MonoidAlgebra.classMulCoeff G (ConjClasses.mk t)
        (ConjClasses.mk t) (ConjClasses.mk (t * k.val)) = 2 * h ^ 2 := by
  classical
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hP
  obtain ⟨ho, hf⟩ := sylow_fusion P hP hi
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := P) 2 (by rw [hP]; decide)
  let t := a.val
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe a).trans ha
  let C := centralizer ({t} : Set G)
  have hle : P.toSubgroup ≤ C := fun x hx => mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (mul_comm (⟨x, hx⟩ : P) a))
  let Q := P.subtype hle
  have hQ : Nat.card Q = 4 :=
    (Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv).trans hP
  let u : Q := ⟨⟨t, hle a.property⟩, a.property⟩
  have hu : u ≠ 1 := by
    intro h
    have he : t = 1 := congrArg (fun x : Q => (x.val : G)) h
    simp [he] at ht
  have huc : u.val ∈ center C :=
    mem_center_iff.mpr (fun x => Subtype.ext (mem_centralizer_singleton_iff.mp x.property))
  have hoQ (x : Q) (hx : x ≠ 1) : orderOf x = 2 := by
    let y : P := ⟨x.val.val, x.property⟩
    have hy : y ≠ 1 := fun h => hx (Subtype.ext (Subtype.ext (congrArg (fun b : P => b.val) h)))
    exact (Subgroup.orderOf_coe x).symm.trans ((Subgroup.orderOf_coe x.val).symm.trans
      ((Subgroup.orderOf_coe y).trans (ho y hy)))
  obtain ⟨φ, hφ, hk⟩ := retraction Q hQ hoQ u hu huc
  let K := φ.ker.map C.subtype
  let : Fintype K := Fintype.ofFinite _
  have hK : Nat.card K = Q.index := (card_map_of_injective C.subtype_injective).trans hk
  have hodd : ¬ 2 ∣ Nat.card K := by rw [hK]; exact Q.not_dvd_index
  let D := centralizer (Q : Set C)
  have hQD : Q.toSubgroup ≤ D := by
    let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hQ
    exact le_centralizer Q.toSubgroup
  refine ⟨t, K, D.index, ⟨hP, a.property, ht, ho, hf, ?_, hodd, ?_, ?_, ?_⟩,
    inferInstance, ?_⟩
  · rw [hK, ← hQ]
    exact Q.toSubgroup.card_mul_index.symm
  · intro x
    constructor
    · intro hx
      exact ⟨map_subtype_le φ.ker hx, fun hd => hodd (hd.trans (K.orderOf_dvd_natCard hx))⟩
    · rintro ⟨hx, ho'⟩
      let z : C := ⟨x, hx⟩
      refine ⟨z, MonoidHom.mem_ker.mpr ?_, rfl⟩
      by_contra hn
      have hd := orderOf_map_dvd φ z
      rw [hoQ _ hn, ← Subgroup.orderOf_coe z] at hd
      exact ho' hd
  · rw [hK]
    exact index_dvd_of_le hQD
  · intro hbot
    have hker : (φ.comp D.subtype).ker = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      have hm : x.val.val ∈ K ⊓ centralizer (P : Set G) := by
        refine ⟨⟨x.val, hx, rfl⟩, fun y hy => ?_⟩
        exact congrArg Subtype.val (mem_centralizer_iff.mp x.property (⟨y, hle hy⟩ : C) hy)
      rw [hbot, mem_bot] at hm
      exact Subtype.ext (Subtype.ext hm)
    have hD := Nat.card_le_card_of_injective _ ((MonoidHom.ker_eq_bot_iff _).mp hker)
    have he := eq_of_le_of_card_ge hQD hD
    rw [hK, he]
  · rw [local_class_count C K Q u t rfl ht rfl φ (hφ u) rfl hodd (fun x hx => hf x t hx ht)]
    exact local_pairs_card hQ hoQ u hu huc φ hφ hk

end Erdos1160.Klein

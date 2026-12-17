module

public import Erdos1160.ComplementPairs
public import Erdos1160.KleinPairs
import all Erdos1160.ComplementPairs

/-! # The sum of class multiplication coefficients over an involution section -/

@[expose] public section

open Subgroup Finset Erdos1160.CharacterRows

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G] [Fact (Nat.Prime 2)]

theorem local_class_count (C K : Subgroup G) [Fintype K] (Q : Sylow 2 C)
    (t : Q) (y : G) (hy : (t.val : G) = y) (ht : orderOf y = 2)
    (hC : C = centralizer ({y} : Set G)) (φ : C →* Q) (hφ : φ t.val = t)
    (hK : K = φ.ker.map C.subtype) (hk : ¬ 2 ∣ Nat.card K)
    (hconj : ∀ x : G, orderOf x = 2 → IsConj x y) :
    ∑ k : K, MonoidAlgebra.classMulCoeff G (ConjClasses.mk y) (ConjClasses.mk y)
      (ConjClasses.mk (y * k.val)) = Nat.card (LocalPairs φ t) := by
  classical
  let I := (ConjClasses.mk y).carrier
  have hi (a : G) : a ∈ I ↔ orderOf a = 2 := by
    rw [show I = (ConjClasses.mk y).carrier from rfl,
      ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    refine ⟨fun h => ?_, hconj a⟩
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    change MulAut.conj g a = y at hg
    rw [← (MulAut.conj g).orderOf_eq a, hg, ht]
  have hm (z : C) : z.val ∈ K ↔ φ z = 1 := by
    rw [hK]
    constructor
    · rintro ⟨u, hu, he⟩
      exact (show u = z from Subtype.ext he) ▸ MonoidHom.mem_ker.mp hu
    · exact fun h => ⟨z, MonoidHom.mem_ker.mpr h, rfl⟩
  let F (k : K) := {q : G × G // q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 * q.2 = y * k.val}
  let f : LocalPairs φ t → Σ k, F k := fun z => by
    obtain ⟨⟨a, b⟩, ha, hb, he⟩ := z
    change φ (a * b) = t at he
    have h : (t.val⁻¹ * (a * b) : C).val ∈ K := by
      rw [hm, map_mul, map_inv, he, hφ, inv_mul_cancel]
    refine ⟨⟨_, h⟩, ⟨a.val, b.val⟩, (hi _).mpr ((Subgroup.orderOf_coe a).trans ha),
      (hi _).mpr ((Subgroup.orderOf_coe b).trans hb), ?_⟩
    change a.val * b.val = y * ((t.val : G)⁻¹ * (a.val * b.val))
    rw [hy, mul_inv_cancel_left]
  have hinj : Function.Injective f := by
    rintro ⟨⟨a, b⟩, _⟩ ⟨⟨u, v⟩, _⟩ he
    have h := congrArg (fun z : Σ k, F k => z.2.val) he
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
  have hle : K ≤ centralizer (zpowers y : Set G) := by
    intro g hg w hw
    have hg' : g ∈ C := map_subtype_le φ.ker (hK ▸ hg)
    rw [hC, mem_centralizer_singleton_iff] at hg'
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hw
    exact (show Commute y g from hg'.symm).zpow_left i
  have heq {r s : Σ k, F k} (h : r.1 = s.1) (he : r.2.val = s.2.val) : r = s := by
    obtain ⟨k, a⟩ := r
    obtain ⟨l, b⟩ := s
    change k = l at h
    subst l
    exact congrArg (Sigma.mk k) (Subtype.ext he)
  have hsurj : Function.Surjective f := by
    rintro ⟨k, ⟨a, b⟩, ha, hb, he⟩
    obtain ⟨ha', hb'⟩ := coset_reversers (zpowers y) K hle hk y y ht rfl ht k ha hb he
    have hcent {x : G} (h : x ∈ reversingClass (zpowers y) y) : x ∈ C := by
      have h' := h.2 y (mem_zpowers y)
      rw [MulAut.conj_apply, inv_eq_self_of_orderOf_eq_two ht, mul_inv_eq_iff_eq_mul] at h'
      rw [hC, mem_centralizer_singleton_iff]
      exact h'
    let x : C := ⟨a, hcent ha'⟩
    let z : C := ⟨b, hcent hb'⟩
    have he' : (t.val⁻¹ * (x * z) : C).val = k.val := by
      change (t.val : G)⁻¹ * (a * b) = k.val
      change a * b = y * k.val at he
      rw [hy, he, inv_mul_cancel_left]
    have ht' := (hm _).mp (he'.symm ▸ k.property)
    rw [map_mul, map_inv, hφ, inv_mul_eq_one] at ht'
    refine ⟨⟨(x, z), (Subgroup.orderOf_coe x).symm.trans ((hi a).mp ha),
      (Subgroup.orderOf_coe z).symm.trans ((hi b).mp hb), ht'.symm⟩, ?_⟩
    exact heq (Subtype.ext he') rfl
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  have hF (k : K) : Nat.card (F k) = MonoidAlgebra.classMulCoeff G (ConjClasses.mk y)
      (ConjClasses.mk y) (ConjClasses.mk (y * k.val)) :=
    (MonoidAlgebra.classMulCoeff_eq ConjClasses.mem_carrier_mk).symm
  rw [hcard, Nat.card_sigma]
  exact sum_congr rfl fun k _ => (hF k).symm

end Erdos1160.Klein

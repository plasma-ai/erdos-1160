module

public import Erdos1160.PrimeSylowElements
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Elements whose order is divisible by a prime occurring once
-/

@[expose] public section

namespace Erdos1160

/-- Every generator of a Sylow subgroup of prime order, multiplied by an element of its
centralizing Hall complement, gives a distinct element with order divisible by the prime. -/
theorem sylow_card_mul_pred_mul_le_card_prime_singular {G : Type*} [Group G] [Finite G]
    {p k : ℕ} [Fact p.Prime] (hk : p.Coprime k)
    (hP : ∀ P : Sylow p G, Nat.card P = p)
    (hC : ∀ P : Sylow p G, Nat.card (Subgroup.centralizer (P : Set G)) = p * k) :
    Nat.card (Sylow p G) * ((p - 1) * k) ≤ Nat.card {x : G // p ∣ orderOf x} := by
  classical
  have hex (P : Sylow p G) : ∃ K : Subgroup G,
      K ≤ Subgroup.centralizer (P : Set G) ∧ Nat.card K = k := by
    let C := Subgroup.centralizer (P : Set G)
    let : IsCyclic P := isCyclic_of_prime_card (hP P)
    have hle : P.toSubgroup ≤ C := Subgroup.le_centralizer (H := P.toSubgroup)
    let R := P.toSubgroup.subgroupOf C
    have hR : Nat.card R = p := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans (hP P)
    let : R.Normal := Subgroup.normalizer_eq_top_iff.mp (by
      rw [← Subgroup.subgroupOf_normalizer_eq hle]
      exact (Subgroup.subgroupOf_eq_top).mpr (Subgroup.centralizer_le_normalizer _))
    have hi : R.index = k := Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos
      (by simpa only [hR] using R.card_mul_index.trans (hC P))
    obtain ⟨T, hT⟩ := Subgroup.exists_right_complement'_of_coprime (N := R) (by rw [hR, hi]; exact hk)
    exact ⟨T.map C.subtype, by rintro _ ⟨x, _, rfl⟩; exact x.property,
      (Subgroup.card_map_of_injective C.subtype_injective).trans (hT.symm.index_eq_card.symm.trans hi)⟩
  choose K hKC hK using hex
  let X (P : Sylow p G) := {x : P // x ≠ 1}
  have hord (P : Sylow p G) (x : X P) : orderOf (x.1 : G) = p := by
    have hd := P.toSubgroup.orderOf_dvd_natCard x.1.property
    rw [hP P] at hd
    exact ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left
      fun h => x.property (Subtype.ext (orderOf_eq_one_iff.mp h))
  have hgen (P : Sylow p G) (x : X P) : Subgroup.zpowers (x.1 : G) = P.toSubgroup :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.1.property) (by rw [Nat.card_zpowers, hord, hP])
  have hcomm (P : Sylow p G) (x : X P) (y : K P) : Commute (x.1 : G) (y : G) :=
    Subgroup.mem_centralizer_iff.mp (hKC P y.property) x.1 x.1.property
  have hydiv (P : Sylow p G) (y : K P) : orderOf (y : G) ∣ k := hK P ▸ (K P).orderOf_dvd_natCard y.property
  obtain ⟨r, _, hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime hk.symm (Fact.out : p.Prime).one_lt
  have hrec (P : Sylow p G) (x : X P) (y : K P) :
      (((x.1 : G) * y) ^ k) ^ r = (x.1 : G) := by
    rw [(hcomm P x y).mul_pow, orderOf_dvd_iff_pow_eq_one.mp (hydiv P y), mul_one, ← pow_mul,
      ← pow_mod_orderOf, hord, hr, pow_one]
  let D := Σ P : Sylow p G, X P × K P
  let f (a : D) : {x : G // p ∣ orderOf x} := ⟨(a.2.1.1 : G) * a.2.2, by
    rw [(hcomm _ _ _).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [hord]; exact hk.coprime_dvd_right (hydiv _ _)), hord]
    exact dvd_mul_right _ _⟩
  have hf : Function.Injective f := by
    rintro ⟨P, x, y⟩ ⟨Q, z, t⟩ he
    have hh : (x.1 : G) * y = (z.1 : G) * t := congrArg Subtype.val he
    have hxz : (x.1 : G) = (z.1 : G) := (hrec P x y).symm.trans
      ((congrArg (fun a : G => (a ^ k) ^ r) hh).trans (hrec Q z t))
    have hPQ := Sylow.ext ((hgen P x).symm.trans ((congrArg Subgroup.zpowers hxz).trans (hgen Q z)))
    subst Q
    have hx : x = z := Subtype.ext (Subtype.ext hxz)
    subst z
    have hy : y = t := Subtype.ext (mul_left_cancel hh)
    subst t
    rfl
  have hx (P : Sylow p G) : Nat.card (X P) = p - 1 := by
    have h := Set.ncard_compl ({1} : Set P)
    rw [Set.ncard_singleton, hP P] at h
    exact h
  have hd : Nat.card D = Nat.card (Sylow p G) * ((p - 1) * k) := by
    let : Fintype (Sylow p G) := Fintype.ofFinite _
    change Nat.card (Σ P : Sylow p G, X P × K P) = _
    rw [Nat.card_sigma]
    simp only [Nat.card_prod, hx, hK, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card, Nat.cast_id]
  exact hd ▸ Nat.card_le_card_of_injective f hf

/-- A prime Sylow subgroup of order exactly `p` forces at least a fraction `1/p`
of the elements to have order divisible by `p`. -/
theorem card_le_prime_mul_card_prime_singular {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card P = p) :
    Nat.card G ≤ p * Nat.card {x : G // p ∣ orderOf x} := by
  classical
  let P : Sylow p G := default
  let N := Subgroup.normalizer (P : Set G)
  let C := Subgroup.centralizer (P : Set G)
  let : IsCyclic P := isCyclic_of_prime_card (hP P)
  have hPC : P.toSubgroup ≤ C := Subgroup.le_centralizer (H := P.toSubgroup)
  let R := P.subtype hPC
  let k := R.index
  have hR : Nat.card R = p := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv).trans (hP P)
  have hC : Nat.card C = p * k := by simpa only [← hR] using R.card_mul_index.symm
  have hle (U V : Sylow p G) : Nat.card (Subgroup.centralizer (U : Set G)) ≤
      Nat.card (Subgroup.centralizer (V : Set G)) := by
    obtain ⟨u, hu⟩ := MulAction.exists_smul_eq G U V
    let c := (MulAut.conj u).toMonoidHom
    have huv : c '' (U : Set G) = (V : Set G) := congrArg (fun S : Sylow p G => (S : Set G)) hu
    have h := Subgroup.map_centralizer_le_centralizer_image (U : Set G) c
    rw [huv] at h
    have hc : Function.Injective c := (MulAut.conj u).injective
    have hcard := Subgroup.card_le_of_le h
    rwa [Subgroup.card_map_of_injective hc] at hcard
  have hsing := sylow_card_mul_pred_mul_le_card_prime_singular
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr R.not_dvd_index) hP
    (fun Q => (Nat.le_antisymm (hle Q P) (hle P Q)).trans hC)
  let f := P.toSubgroup.normalizerMonoidHom
  have hker : Nat.card f.ker = Nat.card C := by
    rw [Subgroup.normalizerMonoidHom_ker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer _)).toEquiv
  have hA : Nat.card (MulAut P) = p - 1 := by
    rw [IsCyclic.card_mulAut, hP, Nat.totient_prime (Fact.out : p.Prime)]
  let : Finite (MulAut P) := Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  have hr : Nat.card f.range ≤ p - 1 := hA ▸ Nat.card_le_card_of_injective _ f.range.subtype_injective
  have hn : Nat.card N ≤ p * k * (p - 1) := by
    have hh := Subgroup.card_ker_mul_card_range f
    change Nat.card f.ker * Nat.card f.range = Nat.card N at hh
    rw [← hh, hker, hC]
    exact Nat.mul_le_mul_left _ hr
  calc
    Nat.card G = Nat.card N * Nat.card (Sylow p G) := by rw [P.card_eq_index_normalizer]; exact N.card_mul_index.symm
    _ ≤ (p * k * (p - 1)) * Nat.card (Sylow p G) := Nat.mul_le_mul_right _ hn
    _ = p * (Nat.card (Sylow p G) * ((p - 1) * k)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hsing

end Erdos1160

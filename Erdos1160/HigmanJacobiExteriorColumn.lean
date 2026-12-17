module

public import Erdos1160.HigmanJacobiProfile
import Mathlib.Order.Fin.Basic

/-!
# Extra Jacobi constraints from a column outside the first action
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private abbrev StrictPair (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

private theorem card_strictPair (d : ℕ) : Fintype.card (StrictPair d) = d.choose 2 := by
  classical
  let E (p : StrictPair d) : {q : Sym2 (Fin d) // ¬ q.IsDiag} :=
    ⟨Sym2.mk p.val.1 p.val.2, fun h => p.property.ne (Sym2.mk_isDiag_iff.mp h)⟩
  have hinj : Function.Injective E := by
    intro p q h
    have he : (⟨p.val, p.property.le⟩ : Idx d) = ⟨q.val, q.property.le⟩ :=
      Sym2.sortEquiv.symm.injective (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun x : Idx d => x.val) he)
  have hsurj : Function.Surjective E := by
    intro p
    let q := Sym2.sortEquiv p.val
    have hq : Sym2.mk q.val.1 q.val.2 = p.val := Sym2.sortEquiv.symm_apply_apply p.val
    have hlt : q.val.1 < q.val.2 := lt_of_le_of_ne q.property fun h =>
      p.property (hq ▸ Sym2.mk_isDiag_iff.mpr h)
    exact ⟨⟨q.val, hlt⟩, Subtype.ext hq⟩
  rw [Fintype.card_congr (Equiv.ofBijective E ⟨hinj, hsurj⟩), Sym2.card_subtype_not_diag,
    Fintype.card_fin]

private abbrev PairAvoiding {d : ℕ} (i : Fin d) :=
  {p : Idx d // p.val.1 < p.val.2 ∧ p.val.1 ≠ i ∧ p.val.2 ≠ i}

private theorem card_pairAvoiding {d : ℕ} (i : Fin d) :
    Nat.card (PairAvoiding i) = (d - 1).choose 2 := by
  classical
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    let E (p : StrictPair d) : PairAvoiding i :=
      ⟨⟨(i.succAbove p.val.1, i.succAbove p.val.2), (Fin.strictMono_succAbove i p.property).le⟩,
        Fin.strictMono_succAbove i p.property, Fin.succAbove_ne _ _, Fin.succAbove_ne _ _⟩
    have hinj : Function.Injective E := by
      intro p q h
      have hu := congrArg (fun z : PairAvoiding i => z.val.val.1) h
      have hv := congrArg (fun z : PairAvoiding i => z.val.val.2) h
      exact Subtype.ext (Prod.ext (Fin.succAbove_right_injective hu) (Fin.succAbove_right_injective hv))
    have hsurj : Function.Surjective E := by
      intro p
      obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq p.property.2.1
      obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq p.property.2.2
      have huv : u < v := (Fin.strictMono_succAbove i).lt_iff_lt.mp (by
        rw [hu, hv]
        exact p.property.1)
      exact ⟨⟨(u, v), huv⟩, Subtype.ext (Subtype.ext (Prod.ext hu hv))⟩
    change Nat.card (PairAvoiding i) = d.choose 2
    rw [Nat.card_congr (Equiv.ofBijective E ⟨hinj, hsurj⟩).symm, Nat.card_eq_fintype_card,
      card_strictPair]

private def jacobiTripleWithVertex {d : ℕ} (i : Fin d) (p : PairAvoiding i) : JacobiTriple d :=
  if hi : i < p.val.val.1 then
    ⟨(i, p.val.val.1, p.val.val.2), hi, p.property.1⟩
  else if hj : i < p.val.val.2 then
    ⟨(p.val.val.1, i, p.val.val.2), lt_of_le_of_ne (le_of_not_gt hi) p.property.2.1, hj⟩
  else
    ⟨(p.val.val.1, p.val.val.2, i), p.property.1, lt_of_le_of_ne (le_of_not_gt hj) p.property.2.2⟩

private theorem diagonalCommutatorPairing_single_eq_zero_of_exterior {d k r : ℕ} (hr : r ≤ k)
    (i : Fin d) (j : Fin k) (hj : r ≤ j.val) (a : ZMod 2) :
    diagonalCommutatorPairing hr i (Pi.single j a) = 0 := by
  by_cases hi : i.val < r
  · have hne : (⟨i.val, hi.trans_le hr⟩ : Fin k) ≠ j := by
      intro he
      have heq : i.val = j.val := congrArg Fin.val he
      omega
    rw [diagonalCommutatorPairing, dite_eq_left hi]
    change (Pi.single j a : Fin k → ZMod 2) ⟨i.val, hi.trans_le hr⟩ = 0
    rw [Pi.single_eq_of_ne hne]
  · simp [diagonalCommutatorPairing, hi]

/-- A nonzero column of the second pairing beyond the first diagonal rank
gives one extra independent constraint for each strict pair avoiding a fixed vertex. -/
theorem choose_sub_one_two_le_finrank_range_restrictedJacobi_of_exterior {d k r : ℕ}
    (hr : r ≤ k) (A : Fin d → (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (i : Fin d) (j : Fin k) (hj : r ≤ j.val) (hij : A i (Pi.single j 1) = 1) :
    (d - 1).choose 2 ≤ Module.finrank (ZMod 2)
      ((jacobiCoefficientMap A).domRestrict (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hr)).ker).range := by
  classical
  let M := jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hr)
  let F := (jacobiCoefficientMap A).domRestrict M.ker
  let I := PairAvoiding i
  let b (γ : I → ZMod 2) (p : Idx d) : Fin k → ZMod 2 :=
    if hp : p.val.1 < p.val.2 ∧ p.val.1 ≠ i ∧ p.val.2 ≠ i then Pi.single j (γ ⟨p, hp⟩) else 0
  have hzero (γ : I → ZMod 2) (p : Idx d) (v : Fin d) :
      diagonalCommutatorPairing hr v (b γ p) = 0 := by
    dsimp only [b]
    split
    · exact diagonalCommutatorPairing_single_eq_zero_of_exterior hr v j hj _
    · exact map_zero _
  let start (γ : I → ZMod 2) : M.ker :=
    ⟨b γ, LinearMap.mem_ker.mpr (by
      funext t
      simp only [M, jacobiCoefficientMap, LinearMap.coe_mk, AddHom.coe_mk, hzero, add_zero, Pi.zero_apply])⟩
  have hzleft (γ : I → ZMod 2) (p : Idx d) (h : p.val.1 = i) : b γ p = 0 := by
    simp [b, h]
  have hzright (γ : I → ZMod 2) (p : Idx d) (h : p.val.2 = i) : b γ p = 0 := by
    simp [b, h]
  have hread (γ : I → ZMod 2) (p : I) : A i (b γ p.val) = γ p := by
    change A i (if hp : p.val.val.1 < p.val.val.2 ∧ p.val.val.1 ≠ i ∧ p.val.val.2 ≠ i then
      Pi.single j (γ ⟨p.val, hp⟩) else 0) = _
    rw [dite_eq_left p.property]
    have hsm := Pi.single_smul' j (γ p) (1 : ZMod 2)
    rw [smul_eq_mul, mul_one] at hsm
    rw [hsm, map_smul, hij, smul_eq_mul, mul_one]
  have htest (γ : I → ZMod 2) (p : I) :
      F (start γ) (jacobiTripleWithVertex i p) = γ p := by
    let u := p.val.val.1
    let v := p.val.val.2
    have huv : u < v := p.property.1
    by_cases hi : i < u
    · rw [jacobiTripleWithVertex, dite_eq_left hi]
      change A i (b γ p.val) + A u (b γ ⟨(i, v), (hi.trans huv).le⟩) +
        A v (b γ ⟨(i, u), hi.le⟩) = _
      rw [hread, hzleft γ _ rfl, hzleft γ _ rfl, map_zero, map_zero, add_zero, add_zero]
    · rw [jacobiTripleWithVertex, dite_eq_right hi]
      by_cases hj' : i < v
      · rw [dite_eq_left hj']
        have hui : u < i := lt_of_le_of_ne (le_of_not_gt hi) p.property.2.1
        change A u (b γ ⟨(i, v), hj'.le⟩) + A i (b γ p.val) +
          A v (b γ ⟨(u, i), hui.le⟩) = _
        rw [hzleft γ _ rfl, hread, hzright γ _ rfl, map_zero, map_zero, zero_add, add_zero]
      · rw [dite_eq_right hj']
        have hvi : v < i := lt_of_le_of_ne (le_of_not_gt hj') p.property.2.2
        change A u (b γ ⟨(v, i), hvi.le⟩) +
          A v (b γ ⟨(u, i), (huv.trans hvi).le⟩) + A i (b γ p.val) = _
        rw [hzright γ _ rfl, hzright γ _ rfl, hread, map_zero, map_zero, zero_add, zero_add]
  let enc (γ : I → ZMod 2) : F.range := ⟨F (start γ), ⟨start γ, rfl⟩⟩
  have henc : Function.Injective enc := by
    intro γ δ h
    funext p
    exact (htest γ p).symm.trans
      ((congrArg (fun a : F.range => a.val (jacobiTripleWithVertex i p)) h).trans (htest δ p))
  have hc := Nat.card_le_card_of_injective enc henc
  rw [Nat.card_fun, Nat.card_zmod, card_pairAvoiding,
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hc

/-- A rank lower bound on the second Jacobi map removes that many further
coefficient bits from the first Jacobi kernel. -/
theorem card_ker_restrictedJacobi_le {d k r s : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (A : Fin d → (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hs : s ≤ Module.finrank (ZMod 2)
      ((jacobiCoefficientMap A).domRestrict (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker).range) :
    Nat.card ((jacobiCoefficientMap A).domRestrict (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker).ker ≤
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) - s) := by
  let M := jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)
  let F := (jacobiCoefficientMap A).domRestrict M.ker
  have h₀ := finrank_ker_diagonalJacobi_add_choose hd hk
  have h₁ := F.finrank_range_add_finrank_ker
  change s ≤ Module.finrank (ZMod 2) F.range at hs
  change Module.finrank (ZMod 2) M.ker + (d.choose 3 - (d - r).choose 3) =
    k * (d * (d + 1) / 2) at h₀
  have hrank : Module.finrank (ZMod 2) F.ker ≤
      k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) - s := by
    omega
  change Nat.card F.ker ≤ _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide) hrank

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.choose_sub_one_two_le_finrank_range_restrictedJacobi_of_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.choose_sub_one_two_le_finrank_range_restrictedJacobi_of_exterior

/-- info: 'Erdos1160.Higman.card_ker_restrictedJacobi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_ker_restrictedJacobi_le

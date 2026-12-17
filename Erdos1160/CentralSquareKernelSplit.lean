module

public import Erdos1160.CentralSquareKernel
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section

open Subgroup

namespace Erdos1160

variable {G : Type*} [Group G] {R : Subgroup G}

private theorem centralSubgroup_pow_four_eq_one_of_card_layer_two
    (hcard : Nat.card (exponentTwoLayer R) = 2) (x : R) : x ^ 4 = 1 := by
  let y : exponentTwoLayer R := ⟨(x : G) ^ 2, square_mem_exponentTwoLayer x.property⟩
  have hy : y ^ 2 = 1 := by
    rw [← hcard]
    exact pow_card_eq_one'
  have he : ((x : G) ^ 2) ^ 2 = 1 := congrArg Subtype.val hy
  apply Subtype.ext
  change (x : G) ^ 4 = 1
  rwa [← pow_mul] at he

private theorem zmod_two_multiplicative_sq (a : Multiplicative (ZMod 2)) : a ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  change 2 • a.toAdd = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

/-- A finite central subgroup with precisely two squares is the product of one
cyclic group of order four and an elementary abelian group. -/
theorem centralSubgroup_mulEquiv_zmodFour_prod_binary [Finite G] (hR : R ≤ center G) {t : ℕ}
    (hcard : Nat.card R = 2 ^ t) (hlayer : Nat.card (exponentTwoLayer R) = 2) :
    2 ≤ t ∧ Nonempty (R ≃* (Multiplicative (ZMod 4) × Multiplicative (Fin (t - 2) → ZMod 2))) := by
  classical
  let : CommGroup R :=
    { (inferInstance : Group R) with
      mul_comm := fun a b => Subtype.ext (mem_center_iff.mp (hR b.property) a) }
  obtain ⟨I, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite R
  let Q := (i : I) → Multiplicative (ZMod (n i))
  let a (i : I) : Q := Pi.mulSingle i (Multiplicative.ofAdd 1)
  have hone (i : I) : (a i i).toAdd = 1 := by simp [a]
  have hoff (i j : I) (hij : i ≠ j) : a j i = 1 := by simp [a, Pi.mulSingle, hij]
  have hfour (x : Q) : x ^ 4 = 1 := by
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← map_pow, centralSubgroup_pow_four_eq_one_of_card_layer_two hlayer, map_one]
  have hfactor (i : I) : n i = 2 ∨ n i = 4 := by
    have hv := congrArg (fun f : Q => (f i).toAdd) (hfour (a i))
    change (4 : ℕ) • (a i i).toAdd = 0 at hv
    rw [hone, nsmul_eq_mul, mul_one] at hv
    have hd : n i ∣ 2 ^ 2 := (ZMod.natCast_eq_zero_iff 4 (n i)).mp hv
    obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hgt := hn i
    interval_cases k
    · simp [h] at hgt
    · exact Or.inl h
    · exact Or.inr h
  let q : R →* R := powMonoidHom 2
  let L : Subgroup Q := (powMonoidHom 2).range
  have hqMap : q.range.map R.subtype = exponentTwoLayer R := by
    rw [MonoidHom.map_range]
    exact centralSubgroupSquare_range hR
  have hqCard : Nat.card q.range = 2 := by
    rw [Nat.card_congr (q.range.equivMapOfInjective R.subtype R.subtype_injective).toEquiv,
      hqMap, hlayer]
  have hL : Nat.card L = 2 := by
    change Nat.card (powMonoidHom (α := Q) 2).range = 2
    rw [← e.map_range_powMonoidHom]
    change Nat.card (q.range.map e.toMonoidHom) = 2
    exact (Nat.card_congr (q.range.equivMapOfInjective e.toMonoidHom e.injective).toEquiv).symm.trans hqCard
  obtain ⟨b, hb, huniq⟩ := (Nat.card_eq_two_iff' (1 : L)).mp hL
  have hexists : ∃ i, n i = 4 := by
    by_contra! hnone
    apply hb
    apply Subtype.ext
    obtain ⟨x, hx⟩ := b.property
    rw [← hx]
    funext i
    change (x i) ^ 2 = 1
    have hi := (hfactor i).resolve_right (hnone i)
    generalize x i = z
    revert z
    rw [hi]
    exact zmod_two_multiplicative_sq
  have hsq_ne (i : I) (hi : n i = 4) : (a i i) ^ 2 ≠ 1 := by
    intro h
    have hv := congrArg Multiplicative.toAdd h
    change (2 : ℕ) • (a i i).toAdd = 0 at hv
    rw [hone, nsmul_eq_mul, mul_one, hi] at hv
    exact (by decide : (2 : ZMod 4) ≠ 0) hv
  let z (i : I) : L := ⟨a i ^ 2, ⟨a i, rfl⟩⟩
  have hz_ne (i : I) (hi : n i = 4) : z i ≠ 1 := by
    intro h
    exact hsq_ne i hi (congrArg (fun y : L => y.1 i) h)
  obtain ⟨i₀, hi₀⟩ := hexists
  have hrest (i : I) (hi : i ≠ i₀) : n i = 2 := by
    refine (hfactor i).resolve_right fun hfour => ?_
    have hz : z i = z i₀ := (huniq _ (hz_ne i hfour)).trans (huniq _ (hz_ne i₀ hi₀)).symm
    have he := congrArg (fun y : L => y.1 i) hz
    change (a i i) ^ 2 = (a i₀ i) ^ 2 at he
    rw [hoff i i₀ hi, one_pow] at he
    exact hsq_ne i hfour he
  let J := {j : I // j ≠ i₀}
  let m := Fintype.card J
  let split : Q ≃* (Multiplicative (ZMod (n i₀)) × ((j : J) → Multiplicative (ZMod (n j)))) :=
    { Equiv.piSplitAt i₀ _ with map_mul' := fun _ _ => rfl }
  let first : Multiplicative (ZMod (n i₀)) ≃* Multiplicative (ZMod 4) :=
    AddEquiv.toMultiplicative (ZMod.ringEquivCongr hi₀).toAddEquiv
  let castTail : ((j : J) → Multiplicative (ZMod (n j))) ≃* (J → Multiplicative (ZMod 2)) :=
    MulEquiv.piCongrRight fun j =>
      AddEquiv.toMultiplicative (ZMod.ringEquivCongr (hrest j j.property)).toAddEquiv
  let indexTail : (J → Multiplicative (ZMod 2)) ≃* (Fin m → Multiplicative (ZMod 2)) :=
    { Equiv.piCongrLeft' (fun _ => Multiplicative (ZMod 2)) (Fintype.equivFin J) with
      map_mul' := fun _ _ => rfl }
  let tail := castTail.trans (indexTail.trans (MulEquiv.piMultiplicative (fun _ : Fin m => ZMod 2)).symm)
  let final := e.trans (split.trans (first.prodCongr tail))
  have hc : 2 ^ t = 2 ^ (2 + m) := by
    rw [← hcard, Nat.card_congr final.toEquiv, Nat.card_prod, pow_add]
    change Nat.card (ZMod 4) * Nat.card (Fin m → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_zmod]
    rfl
  have ht := Nat.pow_right_injective (by decide : 1 < 2) hc
  refine ⟨by omega, ⟨?_⟩⟩
  have hm : t - 2 = m := by omega
  rw [hm]
  exact final

end Erdos1160

/-- info: 'Erdos1160.centralSubgroup_mulEquiv_zmodFour_prod_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralSubgroup_mulEquiv_zmodFour_prod_binary

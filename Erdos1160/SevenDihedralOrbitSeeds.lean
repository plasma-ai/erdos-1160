module

public import Erdos1160.SevenOrbitGenerators
import all Erdos1160.SevenOrbitGenerators
import all Erdos1160.SevenReflectionSmallTwo
import Erdos1160.MarkedOvergroupIndexCount
import Mathlib.Data.Fin.VecNotation

@[expose] public section

open MulAction Subgroup

namespace Erdos1160

variable {V : Type*} [Group V] [Finite V]

private theorem seven_stable_card_gap {τ : MulAut V} (hτ : orderOf τ = 7)
    {r : ℕ} (hV : Nat.card V = 2 ^ r) (K : Subgroup V)
    (hstable : ∀ (a : zpowers τ) {x}, x ∈ K → (a : MulAut V) x ∈ K)
    (hfree : ∀ x ∈ K, τ x = x → x = 1) :
    Nat.card K = 1 ∨ Nat.card K = 8 ∨ 64 ≤ Nat.card K := by
  let A := zpowers τ
  let U : SubMulAction A V := { carrier := K, smul_mem' := hstable }
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hA : IsPGroup 7 A := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hτ, pow_one])
  have hone : (1 : V) ∈ K := K.one_mem
  have hfixed : Nat.card (fixedPoints A U) = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨⟨1, hone⟩, ?_⟩, fun y => ?_⟩
    · intro a
      apply Subtype.ext
      exact map_one (a : MulAut V)
    · apply Subtype.ext
      apply Subtype.ext
      apply hfree (y.val : V) y.val.property
      exact congrArg (fun z : U => (z : V)) (y.property ⟨τ, mem_zpowers τ⟩)
  have hmod := hA.card_modEq_card_fixedPoints U
  change Nat.card K % 7 = Nat.card (fixedPoints A U) % 7 at hmod
  rw [hfixed] at hmod
  obtain ⟨n, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hV ▸ K.card_subgroup_dvd_card)
  rw [he] at hmod ⊢
  by_cases hn : n ≤ 5
  · interval_cases n <;> first | decide | norm_num at hmod
  · exact Or.inr (Or.inr (Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ n by omega)))

theorem exists_two_large_seven_orbits [IsMulCommutative V]
    {r : ℕ} (hV : Nat.card V = 2 ^ r) (hbinary : ∀ x : V, x ^ 2 = 1)
    {τ σ : MulAut V} (hτ : orderOf τ = 7) (hστ : MulAut.conj σ τ = τ⁻¹) :
    ∃ x y : V, 64 ≤ Nat.card ↥(closure (orbit (zpowers τ) x) ⊔ closure (orbit (zpowers τ) y)) := by
  classical
  let : CommGroup V := { ‹Group V› with mul_comm := mul_comm' }
  let A := zpowers τ
  have hfin : IsOfFinOrder τ := orderOf_pos_iff.mp (hτ.symm ▸ (by decide : 0 < 7))
  let f : V →* V :=
    { toFun := fun x => τ x / x
      map_one' := by simp
      map_mul' := by intro x y; rw [map_mul, mul_div_mul_comm] }
  obtain ⟨v, hv⟩ : ∃ v : V, τ v ≠ v := by
    by_contra! h
    have h1 : τ = 1 := MulEquiv.ext h
    rw [h1, orderOf_one] at hτ
    omega
  let x := f v
  let T := closure (orbit A x)
  have hx : x ≠ 1 := fun h => hv (div_eq_one.mp h)
  have hxT : x ∈ T := subset_closure (mem_orbit_self x)
  have hstep (u : V) (hu : u ∈ f.range) : τ u ∈ f.range := by
    obtain ⟨z, rfl⟩ := hu
    exact ⟨τ z, (map_div τ (τ z) z).symm⟩
  have hpow (n : ℕ) (u : V) (hu : u ∈ f.range) : (τ ^ n) u ∈ f.range := by
    induction n with
    | zero => simpa only [pow_zero, MulAut.one_apply] using hu
    | succ n ih => rw [pow_succ', MulAut.mul_apply]; exact hstep _ ih
  have hTD : T ≤ f.range := by
    apply (closure_le _).mpr
    rw [seven_orbit_range hτ]
    rintro _ ⟨i, rfl⟩
    exact hpow i x ⟨v, rfl⟩
  have hfree (u : V) (hu : u ∈ T) (he : τ u = u) : u = 1 := by
    obtain ⟨z, rfl⟩ := hTD hu
    exact seven_fixed_difference hτ hbinary z he
  have hTcard := seven_stable_card_gap hτ hV T (seven_orbit_closure_stable τ x) hfree
  have hTne : Nat.card T ≠ 1 := by
    intro h
    have hb := T.eq_bot_of_card_eq h
    exact hx (hb ▸ hxT : x ∈ (⊥ : Subgroup V))
  rcases hTcard.resolve_left hTne with hT | hT
  · let U := T.map σ.toMonoidHom
    have hUcard : Nat.card U = 8 :=
      (Nat.card_congr (T.equivMapOfInjective σ.toMonoidHom σ.injective).toEquiv).symm.trans hT
    have hτσ : τ * σ = σ * τ⁻¹ := by
      have hs := congrArg Inv.inv hστ
      rw [← map_inv, inv_inv, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hs
      exact hs.symm
    have huStep (u : V) (hu : u ∈ U) : τ u ∈ U := by
      obtain ⟨t, ht, rfl⟩ := Subgroup.mem_map.mp hu
      refine Subgroup.mem_map.mpr ⟨τ⁻¹ t, ?_, ?_⟩
      · exact seven_orbit_closure_stable τ x
          ⟨τ⁻¹, A.inv_mem (mem_zpowers τ)⟩ ht
      · exact DFunLike.congr_fun hτσ.symm t
    have hpowU (n : ℕ) (u : V) (hu : u ∈ U) : (τ ^ n) u ∈ U := by
      induction n with
      | zero => simpa only [pow_zero, MulAut.one_apply] using hu
      | succ n ih => rw [pow_succ', MulAut.mul_apply]; exact huStep _ ih
    have hUstable (a : A) {u : V} (hu : u ∈ U) : (a : MulAut V) u ∈ U := by
      have ha := hfin.mem_zpowers_iff_mem_range_orderOf.mp a.property
      obtain ⟨n, _, hn⟩ := Finset.mem_image.mp ha
      exact hn ▸ hpowU n u hu
    have hdis : Disjoint T U := by
      apply disjoint_iff.mpr
      have hc := seven_stable_card_gap hτ hV (T ⊓ U)
        (fun a _ h => ⟨seven_orbit_closure_stable τ x a h.1, hUstable a h.2⟩)
        (fun u hu => hfree u hu.1)
      have hle := Subgroup.card_le_of_le (inf_le_left : T ⊓ U ≤ T)
      rcases hc with hc | hc | hc
      · exact (T ⊓ U).eq_bot_of_card_eq hc
      · have hIT := Subgroup.eq_of_le_of_card_ge inf_le_left (hT.trans hc.symm).le
        have hTU : T = U := Subgroup.eq_of_le_of_card_ge (hIT ▸ inf_le_right)
          (hUcard.trans hT.symm).le
        have hτT (u : V) (hu : u ∈ T) : τ u ∈ T :=
          seven_orbit_closure_stable τ x ⟨τ, mem_zpowers τ⟩ hu
        have hσT (u : V) (hu : u ∈ T) : σ u ∈ T :=
          hTU.symm ▸ (show σ u ∈ U from Subgroup.mem_map.mpr ⟨u, hu, rfl⟩)
        let t := restrictSevenAut τ T hτT
        let s := restrictSevenAut σ T hσT
        have htpow : t ^ 7 = 1 := MulEquiv.ext fun u => Subtype.ext <| by
          rw [restrictSevenAut_pow_apply]
          exact DFunLike.congr_fun (hτ ▸ pow_orderOf_eq_one τ) (u : V)
        have htne : t ≠ 1 := by
          intro h
          exact hx (hfree x hxT (congrArg (fun e : MulAut T => (e ⟨x, hxT⟩ : V)) h))
        let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
        have ht : orderOf t = 7 := orderOf_eq_prime htpow htne
        have hst : MulAut.conj s t = t⁻¹ := by
          rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
          apply MulEquiv.ext
          intro u
          apply Subtype.ext
          simp only [MulAut.mul_apply, s, t, restrictSevenAut_apply, restrictSevenAut_inv_apply]
          exact DFunLike.congr_fun (mul_inv_eq_iff_eq_mul.mp hστ) (u : V)
        exact (no_seven_inversion_on_small_two_of_dvd_thirty_two (hT.symm ▸ (by decide : 8 ∣ 32)) ht hst).elim
      · omega
    have hlarge : 64 ≤ Nat.card ↥(T ⊔ U) := by
      have hh := Nat.card_le_card_of_injective _ (mul_sup_injective_of_disjoint T U hdis)
      rwa [Nat.card_prod, hT, hUcard] at hh
    have hle : U ≤ closure (orbit A (σ x)) := by
      change T.map σ.toMonoidHom ≤ _
      rw [MonoidHom.map_closure]
      exact closure_mono (seven_orbit_image_subset hστ x)
    exact ⟨x, σ x, hlarge.trans (Subgroup.card_le_of_le (sup_le_sup_left hle T))⟩
  · exact ⟨x, x, by simpa only [sup_idem] using hT⟩

/-- Complete two orbit seeds spanning six binary dimensions by generators of the quotient. -/
theorem seven_orbit_seeds_high_rank [IsMulCommutative V] {r : ℕ}
    (hV : Nat.card V = 2 ^ r) (hbinary : ∀ x : V, x ^ 2 = 1)
    {τ σ : MulAut V} (hτ : orderOf τ = 7) (hστ : MulAut.conj σ τ = τ⁻¹) :
    ∃ w : Fin (r - 4) → V, closure (Set.range (fun i : Fin 7 × Fin (r - 4) =>
      (τ ^ (i.1 : ℕ)) (w i.2))) = ⊤ := by
  classical
  obtain ⟨x, y, hlarge⟩ := exists_two_large_seven_orbits hV hbinary hτ hστ
  let K := closure (orbit (zpowers τ) x) ⊔ closure (orbit (zpowers τ) y)
  obtain ⟨k, hk, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hV ▸ K.card_subgroup_dvd_card)
  have hindex : K.index = 2 ^ (r - k) := by
    have he := K.card_mul_index
    rw [hV, hcard, show r = k + (r - k) by omega, pow_add] at he
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) k) he
  have hlo : 6 ≤ k := by
    change 64 ≤ Nat.card K at hlarge
    rw [hcard] at hlarge
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hlarge
  obtain ⟨v, hv⟩ := exists_relative_generating_tuple_of_index K hindex (pow_ne_zero _ (by decide))
  have hn : (2 ^ (r - k)).primeFactorsList.length ≤ r - 6 := by
    rw [Nat.prime_two.primeFactorsList_pow, List.length_replicate]
    omega
  let i : Fin 2 ⊕ Fin (2 ^ (r - k)).primeFactorsList.length ↪ Fin (r - 4) :=
    finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega))
  let u : Fin 2 ⊕ Fin (2 ^ (r - k)).primeFactorsList.length → V := Sum.elim ![x, y] v
  let w := Function.extend i u fun _ => 1
  have hw (j) : w (i j) = u j := i.injective.extend_apply _ _ _
  let C := closure (Set.range (fun j : Fin 7 × Fin (r - 4) => (τ ^ (j.1 : ℕ)) (w j.2)))
  refine ⟨w, top_unique ?_⟩
  change ⊤ ≤ C
  rw [← hv]
  have hxy (j : Fin 2) : closure (orbit (zpowers τ) (u (.inl j))) ≤ C := by
    apply (closure_le _).mpr
    rw [seven_orbit_range hτ]
    rintro _ ⟨a,rfl⟩
    exact subset_closure ⟨(a,i (.inl j)), by simp only [hw]⟩
  apply sup_le (sup_le (hxy 0) (hxy 1))
  apply (closure_le _).mpr
  rintro _ ⟨j,rfl⟩
  exact subset_closure ⟨(0,i (.inr j)), by simp [hw,u]⟩

end Erdos1160

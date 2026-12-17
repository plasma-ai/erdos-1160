module

public import Erdos1160.NormalPrime
import all Erdos1160.OrderTwelve
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Actions of order twelve complements on the group of order seven

The cyclic-four and Klein-four factors act through the two-torsion of the
target. A nontrivial twist forces the order-three kernel into the kernel
of every action on the group of order seven.
-/

@[expose] public section

namespace Erdos1160

private abbrev Target84 := MulAut (CyclicPrime 7)

private theorem card_target84 : Nat.card Target84 = 6 := by
  rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  decide

private theorem target84_cyclic : IsCyclic Target84 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have h7 : Nat.card (CyclicPrime 7) = 7 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e : Target84 ≃* (ZMod 7)ˣ :=
    cast (congrArg (fun n => Target84 ≃* (ZMod n)ˣ) h7)
      (IsCyclic.mulAutMulEquiv (CyclicPrime 7))
  exact isCyclic_of_injective e.toMonoidHom e.injective

private theorem card_target84_involutions :
    Nat.card {a : Target84 // a ^ 2 = 1} ≤ 2 := by
  classical
  let : IsCyclic Target84 := target84_cyclic
  let : Finite Target84 := Finite.of_injective
    (fun e : Target84 => (e : CyclicPrime 7 → CyclicPrime 7)) DFunLike.coe_injective
  let : Fintype Target84 := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le (by decide)

private theorem card_four_actions_on_seven_le :
    Nat.card (Four →* Target84) ≤ 2 := by
  classical
  let : Finite Target84 := Finite.of_injective
    (fun e : Target84 => (e : CyclicPrime 7 → CyclicPrime 7)) DFunLike.coe_injective
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Four)
  have hFour : Nat.card Four = 4 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hx₄ : x ^ 4 = 1 := by simpa only [hFour] using pow_card_eq_one' (x := x)
  let encode (f : Four →* Target84) : {a : Target84 // a ^ 2 = 1} :=
    ⟨f x, by
      apply orderOf_dvd_iff_pow_eq_one.mp
      have hd₄ : orderOf (f x) ∣ 4 :=
        orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow, hx₄, map_one])
      have hd₆ : orderOf (f x) ∣ 6 := card_target84 ▸ orderOf_dvd_natCard (f x)
      exact Nat.dvd_gcd hd₄ hd₆⟩
  refine (Nat.card_le_card_of_injective encode fun f g h => ?_).trans card_target84_involutions
  apply (MonoidHom.eq_iff_eq_on_generator (fun y => by rw [hx]; exact Subgroup.mem_top y) f g).mpr
  exact congrArg Subtype.val h

private theorem card_klein_actions_on_seven_le :
    Nat.card (Klein →* Target84) ≤ 4 := by
  classical
  let : Finite Target84 := Finite.of_injective
    (fun e : Target84 => (e : CyclicPrime 7 → CyclicPrime 7)) DFunLike.coe_injective
  let x : Klein := Multiplicative.ofAdd ((1 : ZMod 2), 0)
  let y : Klein := Multiplicative.ofAdd ((0 : ZMod 2), 1)
  have hcases : ∀ z : Klein, z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by decide +kernel
  have hx₂ : x ^ 2 = 1 := by decide +kernel
  have hy₂ : y ^ 2 = 1 := by decide +kernel
  let T := {a : Target84 // a ^ 2 = 1}
  let encode (f : Klein →* Target84) : T × T :=
    (⟨f x, by rw [← map_pow, hx₂, map_one]⟩, ⟨f y, by rw [← map_pow, hy₂, map_one]⟩)
  have hi : Function.Injective encode := by
    intro f g h
    have hx : f x = g x := congrArg (fun a : T × T => a.1.val) h
    have hy : f y = g y := congrArg (fun a : T × T => a.2.val) h
    apply MonoidHom.ext
    intro z
    rcases hcases z with rfl | rfl | rfl | rfl
    · rw [map_one, map_one]
    · exact hx
    · exact hy
    · rw [map_mul, map_mul, hx, hy]
  calc
    _ ≤ Nat.card (T × T) := Nat.card_le_card_of_injective encode hi
    _ ≤ 4 := by
      rw [Nat.card_prod]
      exact Nat.mul_le_mul card_target84_involutions card_target84_involutions

private theorem card_alternating_four_actions_on_seven_le :
    Nat.card (alternatingGroup (Fin 4) →* Target84) ≤ 3 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : IsCyclic Target84 := target84_cyclic
  let A := alternatingGroup (Fin 4)
  let : Finite (Abelianization A) := inferInstanceAs (Finite (A ⧸ commutator A))
  let e : (A →* Target84) ≃ (Abelianization A →* Target84) := Abelianization.lift
  have hc : Nat.card (Abelianization A) = 3 := by
    change Nat.card (A ⧸ commutator A) = 3
    rw [← (commutator A).index_eq_card, Subgroup.index_eq_card_div,
      ← alternatingGroup.kleinFour_eq_commutator (by simp),
      alternatingGroup.kleinFour_card_of_card_eq_four (by simp),
      nat_card_alternatingGroup, Nat.card_fin]
    decide
  exact (Nat.card_congr e).le.trans ((card_actions_on_prime_le 7 (Abelianization A)).trans_eq hc)

private theorem card_trivial_twist_actions_on_seven_le {D : Type} [Group D] [Finite D]
    (ψ : D →* MulAut Three) {b : ℕ} (hD : Nat.card (D →* Target84) ≤ b) :
    Nat.card (Three ⋊[ψ] D →* Target84) ≤ 3 * b := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Finite Target84 := Finite.of_injective
    (fun e : Target84 => (e : CyclicPrime 7 → CyclicPrime 7)) DFunLike.coe_injective
  let (P : Type) [Group P] [Finite P] : Finite (P →* Target84) := Finite.of_injective
    (fun f : P →* Target84 => (f : P → Target84)) DFunLike.coe_injective
  let code (f : Three ⋊[ψ] D →* Target84) :=
    (f.comp SemidirectProduct.inl, f.comp SemidirectProduct.inr)
  have hi : Function.Injective code := by
    intro f g h
    exact SemidirectProduct.hom_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hThree : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  calc
    _ ≤ Nat.card ((Three →* Target84) × (D →* Target84)) := Nat.card_le_card_of_injective code hi
    _ ≤ 3 * b := by
      rw [Nat.card_prod]
      exact Nat.mul_le_mul ((card_actions_on_prime_le 7 Three).trans_eq hThree) hD

private theorem card_nontrivial_twist_actions_on_seven_le {D : Type} [Group D] [Finite D]
    (ψ : D →* MulAut Three) (hψ : ψ ≠ 1) {b : ℕ} (hD : Nat.card (D →* Target84) ≤ b) :
    Nat.card (Three ⋊[ψ] D →* Target84) ≤ b := by
  classical
  let : IsCyclic Target84 := target84_cyclic
  let : Finite Target84 := Finite.of_injective
    (fun e : Target84 => (e : CyclicPrime 7 → CyclicPrime 7)) DFunLike.coe_injective
  let : Finite (D →* Target84) := Finite.of_injective
    (fun f : D →* Target84 => (f : D → Target84)) DFunLike.coe_injective
  have hThree : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : Fact (Nat.Prime (Nat.card Three)) := ⟨hThree ▸ Nat.prime_three⟩
  obtain ⟨d, hd⟩ : ∃ d : D, ψ d ≠ 1 := by
    by_contra! h
    exact hψ (MonoidHom.ext (fun x => h x))
  obtain ⟨x, hx⟩ : ∃ x : Three, ψ d x ≠ x := by
    by_contra! h
    exact hd (MulEquiv.ext (fun x => h x))
  have hkill (f : Three ⋊[ψ] D →* Target84) :
      f.comp SemidirectProduct.inl = 1 := by
    let g := f.comp SemidirectProduct.inl
    have he : g (ψ d x) = g x := by
      change f (SemidirectProduct.inl (ψ d x)) = f (SemidirectProduct.inl x)
      simp only [SemidirectProduct.inl_aut, map_mul, map_inv]
      rw [mul_comm' (f (SemidirectProduct.inr d)), mul_assoc, mul_inv_cancel, mul_one]
    have hne : g.ker ≠ ⊥ := fun h => hx ((g.ker_eq_bot_iff.mp h) he)
    exact MonoidHom.ker_eq_top_iff.mp (g.ker.eq_bot_or_eq_top_of_prime_card.resolve_left hne)
  refine (Nat.card_le_card_of_injective
    (fun f : Three ⋊[ψ] D →* Target84 => f.comp SemidirectProduct.inr) ?_).trans hD
  intro f g h
  exact SemidirectProduct.hom_ext ((hkill f).trans (hkill g).symm) h

private theorem card_four_nontrivial_twists_le :
    Nat.card {ψ : Four →* MulAut Three // ψ ≠ 1} ≤ 1 := by
  classical
  let : Finite (MulAut Three) := Finite.of_injective
    (fun e : MulAut Three => (e : Three → Three)) DFunLike.coe_injective
  let S := Four →* MulAut Three
  let : Finite S := Finite.of_injective (fun f : S => (f : Four → MulAut Three))
    DFunLike.coe_injective
  let : Fintype S := Fintype.ofFinite _
  have hThree : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hAut : Nat.card (MulAut Three) = 2 := by
    rw [IsCyclic.card_mulAut, hThree]
    decide
  have hc : Fintype.card S ≤ 2 := by
    rw [← Nat.card_eq_fintype_card, ← hAut]
    exact card_hom_four_le
  change Nat.card {ψ : S // ¬ψ = 1} ≤ 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun ψ : S => ψ = 1)]
  have he : Fintype.card {ψ : S // ψ = 1} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨1, rfl⟩, fun x => Subtype.ext x.property⟩
  omega

end Erdos1160

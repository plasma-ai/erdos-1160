module

public import Erdos1160.GroupExtensionCount
public import Erdos1160.PrimePrefixWords

/-!
# Extensions over triangular prime-power generators

Matching the lift actions and the kernel defects of the power and
commutator relations determines the marked extension.
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.PrimePresentation

variable {N E E' Q : Type*} [Group N] [Group E] [Group E'] [Group Q]
variable [Finite E] [Finite E']

private theorem surjective_of_range_ker_and_generators {F H : Type*} [Group F] [Group H]
    (S : GroupExtension N F Q) (f : H →* F) {n : ℕ}
    (q : Fin n → Q) (hq : closure (Set.range q) = ⊤)
    (hker : S.inl.range ≤ f.range) (hgen : ∀ j, q j ∈ f.range.map S.rightHom) :
    Function.Surjective f := by
  apply MonoidHom.range_eq_top.mp
  have hmap : f.range.map S.rightHom = ⊤ := by
    apply top_unique
    rw [← hq, closure_le]
    rintro _ ⟨j, rfl⟩
    exact hgen j
  have hker' : S.rightHom.ker ≤ f.range := S.range_inl_eq_ker_rightHom ▸ hker
  rw [← Subgroup.comap_map_eq_self hker', hmap, Subgroup.comap_top]

private theorem generatorPrefix_map {G H : Type*} [Group G] [Group H] {n : ℕ}
    (f : G →* H) (v : Fin n → G) (k : ℕ) :
    (generatorPrefix v k).map f = generatorPrefix (f ∘ v) k := by
  rw [generatorPrefix, MonoidHom.map_closure, Set.image_image]
  rfl

private theorem generatorPrefix_full {G : Type*} [Group G] {n : ℕ} (v : Fin n → G) :
    generatorPrefix v n = closure (Set.range v) := by
  rw [generatorPrefix, show {j : Fin n | j.val < n} = Set.univ from Set.eq_univ_of_forall Fin.isLt,
    Set.image_univ]

/-- The paired lifts and the diagonal kernel determine a marked isomorphism
carrying each lift to its counterpart if the triangular relations agree. -/
theorem extension_equiv_of_triangular_pair_with_lifts {p n : ℕ} (hp : 0 < p) (hQ : Nat.card Q = p ^ n)
    (S : GroupExtension N E Q) (T : GroupExtension N E' Q) (q : Fin n → Q)
    (hq : closure (Set.range q) = ⊤) (x : Fin n → E) (y : Fin n → E')
    (hx : ∀ j, S.rightHom (x j) = q j) (hy : ∀ j, T.rightHom (y j) = q j)
    (hact : ∀ j, S.conjAct (x j) = T.conjAct (y j))
    (hpow : ∀ j, (x j, y j) ^ p ∈ (S.inl.prod T.inl).range ⊔
      generatorPrefix (fun i => (x i, y i)) j.val)
    (hcomm : ∀ a b, b < a → ⁅(x a, y a), (x b, y b)⁆ ∈ (S.inl.prod T.inl).range ⊔
      generatorPrefix (fun i => (x i, y i)) a.val) :
    ∃ e : S.Equiv T, ∀ j, e.toMulEquiv (x j) = y j := by
  classical
  let d := S.inl.prod T.inl
  let D := d.range
  let v (j : Fin n) := (x j, y j)
  let P := D ⊔ closure (Set.range v)
  have hDP : D ≤ P := le_sup_left
  have hvP : closure (Set.range v) ≤ P := le_sup_right
  let z (j : Fin n) : P := ⟨v j, hvP (subset_closure (Set.mem_range_self j))⟩
  let K := D.subgroupOf P
  have hnorm (j : Fin n) : v j ∈ normalizer (D : Set (E × E')) := by
    apply mem_normalizer_fintype
    rintro _ ⟨k, rfl⟩
    refine ⟨S.conjAct (x j) k, Prod.ext ?_ ?_⟩
    · exact S.inl_conjAct_comm
    · rw [hact j]
      exact T.inl_conjAct_comm
  have hvN : closure (Set.range v) ≤ normalizer (D : Set (E × E')) := by
    rw [closure_le]
    rintro _ ⟨j, rfl⟩
    exact hnorm j
  let : K.Normal := (normal_subgroupOf_iff_le_normalizer hDP).2 (sup_le D.le_normalizer hvN)
  let π := QuotientGroup.mk' K
  let w := π ∘ z
  have hpre (k : ℕ) : (K ⊔ generatorPrefix z k).map P.subtype = D ⊔ generatorPrefix v k := by
    rw [Subgroup.map_sup, map_subgroupOf_eq_of_le hDP, generatorPrefix_map]
    rfl
  have hspan : K ⊔ closure (Set.range z) = ⊤ := by
    apply Subgroup.map_injective P.subtype_injective
    rw [← generatorPrefix_full, hpre, generatorPrefix_full, Subgroup.map_top, Subgroup.range_subtype]
  have hKmap : K.map π = ⊥ :=
    (Subgroup.map_eq_bot_iff K).2 (le_of_eq (QuotientGroup.ker_mk' K).symm)
  have hwspan : closure (Set.range w) = ⊤ := by
    have hm := congrArg (Subgroup.map π) hspan
    rw [Subgroup.map_sup, hKmap, bot_sup_eq, ← generatorPrefix_full, generatorPrefix_map,
      generatorPrefix_full, Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective K)] at hm
    exact hm
  have hpres (k : ℕ) (u : P) (hu : (u : E × E') ∈ D ⊔ generatorPrefix v k) :
      π u ∈ generatorPrefix w k := by
    have hu' : u ∈ K ⊔ generatorPrefix z k := by
      rw [← hpre] at hu
      obtain ⟨s, hs, he⟩ := Subgroup.mem_map.mp hu
      exact (P.subtype_injective he) ▸ hs
    have hm := Subgroup.mem_map_of_mem π hu'
    rw [Subgroup.map_sup, hKmap, bot_sup_eq, generatorPrefix_map] at hm
    exact hm
  have hpw (j : Fin n) : w j ^ p ∈ generatorPrefix w j.val := by
    have hw := hpres j.val (z j ^ p) (hpow j)
    simpa only [w, Function.comp_apply, map_pow] using hw
  have hcw (a b : Fin n) (hab : b < a) :
      ⁅w a, w b⁆ ∈ generatorPrefix w a.val := by
    have hw := hpres a.val ⁅z a, z b⁆ (hcomm a b hab)
    simpa only [w, Function.comp_apply, map_commutatorElement] using hw
  have hcardQ : Nat.card (P ⧸ K) ≤ p ^ n := by
    have hc := card_generatorPrefix_le hp w n le_rfl hpw hcw
    simpa only [generatorPrefix_full, hwspan, Subgroup.card_top] using hc
  have hKcard : Nat.card K = Nat.card N := by
    have hd : Function.Injective d := fun a b h => S.inl_injective (congrArg Prod.fst h)
    exact (Nat.card_congr (Subgroup.equivMapOfInjective K P.subtype P.subtype_injective).toEquiv).trans
      ((congrArg (fun U : Subgroup (E × E') => Nat.card U) (map_subgroupOf_eq_of_le hDP)).trans
        (Nat.card_congr (MonoidHom.ofInjective hd).toEquiv).symm)
  have hPcard : Nat.card P ≤ Nat.card N * Nat.card Q := by
    rw [K.card_eq_card_quotient_mul_card_subgroup, hKcard, mul_comm, hQ]
    exact Nat.mul_le_mul_left _ hcardQ
  let l := (MonoidHom.fst E E').comp P.subtype
  let r := (MonoidHom.snd E E').comp P.subtype
  let i (a : N) : P := ⟨d a, hDP ⟨a, rfl⟩⟩
  have hl : Function.Surjective l := surjective_of_range_ker_and_generators S l q hq
    (by rintro _ ⟨a, rfl⟩; exact ⟨i a, rfl⟩)
    (fun j => ⟨x j, ⟨z j, rfl⟩, hx j⟩)
  have hr : Function.Surjective r := surjective_of_range_ker_and_generators T r q hq
    (by rintro _ ⟨a, rfl⟩; exact ⟨i a, rfl⟩)
    (fun j => ⟨y j, ⟨z j, rfl⟩, hy j⟩)
  have hE : Nat.card N * Nat.card Q = Nat.card E :=
    (Nat.card_prod ..).symm.trans (Nat.card_congr S.normalizedSection.coordinateEquiv)
  have hE' : Nat.card N * Nat.card Q = Nat.card E' :=
    (Nat.card_prod ..).symm.trans (Nat.card_congr T.normalizedSection.coordinateEquiv)
  let le := MulEquiv.ofBijective l (hl.bijective_of_nat_card_le (hPcard.trans_eq hE))
  let re := MulEquiv.ofBijective r (hr.bijective_of_nat_card_le (hPcard.trans_eq hE'))
  let f := le.symm.trans re
  have heq : P ≤ (S.rightHom.comp (MonoidHom.fst E E')).eqLocus
      (T.rightHom.comp (MonoidHom.snd E E')) := by
    apply sup_le
    · rintro _ ⟨a, rfl⟩
      change S.rightHom (S.inl a) = T.rightHom (T.inl a)
      simp
    · rw [closure_le]
      rintro _ ⟨j, rfl⟩
      exact (hx j).trans (hy j).symm
  refine ⟨GroupExtension.Equiv.ofMonoidHom f.toMonoidHom ?_ ?_, ?_⟩
  · ext a
    change re (le.symm (S.inl a)) = T.inl a
    have ha : le (i a) = S.inl a := rfl
    rw [← ha, le.symm_apply_apply]
    rfl
  · ext g
    change T.rightHom (re (le.symm g)) = S.rightHom g
    have hg := heq (le.symm g).property
    change S.rightHom (le (le.symm g)) = T.rightHom (re (le.symm g)) at hg
    rw [le.apply_symm_apply] at hg
    exact hg.symm
  · intro j
    change re (le.symm (le (z j))) = y j
    rw [le.symm_apply_apply]
    rfl

/-- The paired lifts and the diagonal kernel determine a marked isomorphism
if the powers and commutators agree modulo the preceding paired lifts. -/
theorem extension_equiv_of_triangular_pair {p n : ℕ} (hp : 0 < p) (hQ : Nat.card Q = p ^ n)
    (S : GroupExtension N E Q) (T : GroupExtension N E' Q) (q : Fin n → Q)
    (hq : closure (Set.range q) = ⊤) (x : Fin n → E) (y : Fin n → E')
    (hx : ∀ j, S.rightHom (x j) = q j) (hy : ∀ j, T.rightHom (y j) = q j)
    (hact : ∀ j, S.conjAct (x j) = T.conjAct (y j))
    (hpow : ∀ j, (x j, y j) ^ p ∈ (S.inl.prod T.inl).range ⊔
      generatorPrefix (fun i => (x i, y i)) j.val)
    (hcomm : ∀ a b, b < a → ⁅(x a, y a), (x b, y b)⁆ ∈ (S.inl.prod T.inl).range ⊔
      generatorPrefix (fun i => (x i, y i)) a.val) : Nonempty (S.Equiv T) := by
  obtain ⟨e, _⟩ := extension_equiv_of_triangular_pair_with_lifts hp hQ S T q hq x y hx hy
    hact hpow hcomm
  exact ⟨e⟩

end Erdos1160.PrimePresentation

/-- info: 'Erdos1160.PrimePresentation.extension_equiv_of_triangular_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimePresentation.extension_equiv_of_triangular_pair

/-- info: 'Erdos1160.PrimePresentation.extension_equiv_of_triangular_pair_with_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimePresentation.extension_equiv_of_triangular_pair_with_lifts

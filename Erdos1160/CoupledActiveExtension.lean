module

public import Erdos1160.SingleActiveExtension
import all Erdos1160.SingleActiveExtension

/-!
# Coupled square and swap data for one active lift

The square of a passive lift and its swap with the active lift obey a single
kernel relation. Count these two values together.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

private def activePairRelation {N : Type*} [CommGroup N] (α : MulAut N) : N × N →* N where
  toFun p := α p.1 * p.1⁻¹ * p.2 ^ 2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv_rev, mul_pow]
    ac_rfl

private theorem activePairRelation_ker_card_le {N : Type*} [CommGroup N] [Finite N]
    (hN : Nat.card N = 4) (α : MulAut N) (hα : α ≠ 1) :
    Nat.card (activePairRelation α).ker ≤ 8 := by
  let d := activePairRelation α
  have hne : d.range ≠ ⊥ := by
    intro h
    apply hα
    ext a
    have hm : d (a, 1) ∈ d.range := ⟨(a, 1), rfl⟩
    rw [h, Subgroup.mem_bot] at hm
    change α a * a⁻¹ * (1 : N) ^ 2 = 1 at hm
    rw [one_pow, mul_one, mul_inv_eq_one] at hm
    exact hm
  have htwo : 2 ≤ Nat.card d.range := (d.range.one_lt_card_iff_ne_bot).mpr hne
  have hprod := Subgroup.card_ker_mul_card_range d
  rw [Nat.card_prod, hN] at hprod
  change Nat.card d.ker ≤ 8
  by_contra! h
  have hlarge := Nat.mul_le_mul h htwo
  omega

private theorem activePairRelation_of_lifts {N E Q : Type*} [CommGroup N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (x y : E) (α : MulAut N)
    (hx : S.conjAct x = α) (hy : S.conjAct y = 1) (a b : N)
    (ha : y ^ 2 = S.inl a) (hb : y * x = S.inl b * (x * y)) :
    (a, b) ∈ (activePairRelation α).ker := by
  have hy' : MulAut.conj x y = S.inl b⁻¹ * y := by
    change x * y * x⁻¹ = S.inl b⁻¹ * y
    calc
      _ = S.inl b⁻¹ * (S.inl b * (x * y)) * x⁻¹ := by rw [map_inv]; group
      _ = _ := by rw [← hb]; group
  have hc : S.inl (α a) = S.inl (b⁻¹ ^ 2 * a) := by
    rw [← hx, S.inl_conjAct_comm, ← ha]
    change (MulAut.conj x) (y ^ 2) = _
    rw [map_pow, hy', (commute_inl_of_trivial_lift S y hy b⁻¹).symm.mul_pow,
      ha, map_mul, map_pow]
  have h := S.inl_injective hc
  change α a * a⁻¹ * b ^ 2 = 1
  rw [h]
  group

private abbrev PassiveSwapPosition :=
  {p : ElementarySwapPosition (Fin 7) // p.val.1 ≠ 0}

private def activeSwapPosition (i : Fin 6) : ElementarySwapPosition (Fin 7) :=
  ⟨(0, i.succ), Fin.succ_pos _⟩

/-- At a fixed nonidentity action, the active square, six paired records and
fifteen passive swaps leave at most thirty-four binary choices. -/
theorem gWith_coupled_single_active_seven_lifts_le {N Q : Type} [CommGroup N] [CommGroup Q]
    [Finite N] (P : FiniteGrp.{0} → Prop) (n : ℕ) (hN : Nat.card N = 4) (α : MulAut N)
    (hα : α ≠ 1) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 7 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1) :
    gWith P n ≤ 2 ^ 34 := by
  classical
  let C := classesWith P n
  let : Finite C := (classesWith_finite P n).to_subtype
  let Fixed := {z : N // α z = z}
  let Pair := (activePairRelation α).ker
  let Code := Fixed × (Fin 6 → Pair) × (PassiveSwapPosition → Fixed)
  have hrep (c : C) : ∃ E : FiniteGrp.{0}, Nat.card E = n ∧ P E ∧ cls E = c.val := by
    obtain ⟨E, ⟨hE, hPE⟩, hcls⟩ := c.property
    exact ⟨E, hE, hPE, hcls⟩
  choose E hE hPE hcls using hrep
  choose S x hbij hactive hpassive using fun c => hP (E c) (hE c) (hPE c)
  have hsquare (c : C) (i : Fin 7) : ∃ a : N, x c i ^ 2 = (S c).inl a := by
    have hk : x c i ^ 2 ∈ (S c).rightHom.ker := by
      change (S c).rightHom (x c i ^ 2) = 1
      rw [map_pow, hQ]
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp ((S c).range_inl_eq_ker_rightHom ▸ hk)
    exact ⟨a, ha.symm⟩
  have hswap (c : C) (p : ElementarySwapPosition (Fin 7)) :
      ∃ b : N, x c p.val.2 * x c p.val.1 = (S c).inl b * (x c p.val.1 * x c p.val.2) := by
    let y := x c p.val.1
    let z := x c p.val.2
    have hk : z * y * (y * z)⁻¹ ∈ (S c).rightHom.ker := by
      change (S c).rightHom (z * y * (y * z)⁻¹) = 1
      simp only [map_mul, map_inv]
      rw [mul_comm ((S c).rightHom z) ((S c).rightHom y), mul_inv_cancel]
    obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp ((S c).range_inl_eq_ker_rightHom ▸ hk)
    exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩
  choose a ha using hsquare
  choose b hb using hswap
  let code (c : C) : Code :=
    (⟨a c 0, by
      have h := fixed_square_of_active_lift (S c) (x c 0) (a c 0) (ha c 0)
      rwa [hactive c] at h⟩,
     fun i => ⟨(a c i.succ, b c (activeSwapPosition i)),
      activePairRelation_of_lifts (S c) (x c 0) (x c i.succ) α (hactive c)
        (hpassive c i.succ (Fin.succ_ne_zero _)) _ _ (ha c i.succ) (hb c (activeSwapPosition i))⟩,
     fun p => ⟨b c p.val, by
      have hj : p.val.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.val.property)
      have h := fixed_swap_of_passive_lifts (S c) (x c 0) (x c p.val.val.1) (x c p.val.val.2)
        (hpassive c _ p.property) (hpassive c _ hj) (b c p.val) (hb c p.val)
      rwa [hactive c] at h⟩)
  have hinj : Function.Injective code := by
    intro c c' h
    have ha' (i : Fin 7) : a c i = a c' i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact congrArg (fun d : Code => d.1.val) h
      · exact congrArg (fun d : Code => (d.2.1 j).val.1) h
    have hb' (p : ElementarySwapPosition (Fin 7)) : b c p = b c' p := by
      by_cases hp : p.val.1 = 0
      · have hpos : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
        let j := p.val.2.pred hpos
        have heq : p = activeSwapPosition j := by
          apply Subtype.ext
          exact Prod.ext hp (Fin.succ_pred p.val.2 hpos).symm
        rw [heq]
        exact congrArg (fun d : Code => (d.2.1 j).val.2) h
      · exact congrArg (fun d : Code => (d.2.2 ⟨p, hp⟩).val) h
    have hact (i : Fin 7) : (S c).conjAct (x c i) = (S c').conjAct (x c' i) := by
      by_cases hi : i = 0
      · subst i; rw [hactive, hactive]
      · rw [hpassive c i hi, hpassive c' i hi]
    have he := mulEquiv_of_same_elementary_lifts (S c) (S c') (x c) (x c') hact
      (fun i => ⟨a c i, ha c i, by simpa only [ha' i] using ha c' i⟩)
      (fun i j hij => by
        let p : ElementarySwapPosition (Fin 7) := ⟨(i, j), hij⟩
        exact ⟨b c p, hb c p, by simpa only [hb' p] using hb c' p⟩)
      (hbij c) (hbij c')
    exact Subtype.ext ((hcls c).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls c')))
  have hfixed : Nat.card Fixed ≤ 2 := card_fixed_automorphism_order_four_le hN α hα
  have hpair : Nat.card Pair ≤ 8 := activePairRelation_ker_card_le hN α hα
  have hslots : Nat.card PassiveSwapPosition = 15 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  change Nat.card C ≤ _
  refine (Nat.card_le_card_of_injective code hinj).trans ?_
  change Nat.card (Fixed × (Fin 6 → Pair) × (PassiveSwapPosition → Fixed)) ≤ _
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, hslots]
  exact (Nat.mul_le_mul hfixed (Nat.mul_le_mul (Nat.pow_le_pow_left hpair 6)
    (Nat.pow_le_pow_left hfixed 15))).trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.gWith_coupled_single_active_seven_lifts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_coupled_single_active_seven_lifts_le

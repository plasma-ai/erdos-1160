module

public import Erdos1160.SevenDihedralOrbitSeeds
public import Erdos1160.Order3584DihedralStructure
import all Erdos1160.PrimeDihedralExtensionCount
import all Erdos1160.Order768NormalSylowBudget
import all Erdos1160.PrimeDihedralChart
import Erdos1160.DihedralFixedSquare

@[expose] public section

namespace GroupExtension.DihedralPrimeLifts

variable {N E : Type*} [Group N] [Group E]
variable {p : ℕ} {S : GroupExtension N E (DihedralGroup p)}

/-- The reflection square is fixed under conjugation by the rotation lift. -/
theorem rotation_fixes_square (d : S.DihedralPrimeLifts) :
    S.conjAct d.rotation d.square = d.square := by
  have hs : S.inl d.square = d.reflection ^ 2 := by
    apply Function.invFun_eq
    rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
      map_pow, d.rightHom_reflection, sq, DihedralGroup.sr_mul_self]
  have hr : d.reflection ^ 2 * d.rotation * (d.reflection ^ 2)⁻¹ = d.rotation := calc
    _ = d.reflection * (d.reflection * d.rotation * d.reflection⁻¹) * d.reflection⁻¹ := by
      simp only [pow_two]
      group
    _ = d.reflection * d.rotation⁻¹ * d.reflection⁻¹ := by rw [d.conjugation]
    _ = (d.reflection * d.rotation * d.reflection⁻¹)⁻¹ := by group
    _ = _ := by rw [d.conjugation, inv_inv]
  apply S.inl_injective
  rw [S.inl_conjAct_comm, hs, ← mul_inv_eq_iff_eq_mul.mp hr, mul_inv_cancel_right]

end GroupExtension.DihedralPrimeLifts

namespace Erdos1160

/-- The fixed subgroup of a nontrivial order-seven automorphism of a binary group has index at least eight. -/
theorem card_seven_fixed_le {N : Type*} [Group N] [Finite N]
    {a : ℕ} (hN : Nat.card N = 2 ^ a) (f : MulAut N) (hc : f ^ 7 = 1) (hf : f ≠ 1) :
    Nat.card {x : N // f x = x} ≤ 2 ^ (a - 3) := by
  let R := Subgroup.zpowers f
  let F := FixedPoints.subgroup R N
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hR : IsPGroup 7 R := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers, orderOf_eq_prime hc hf, pow_one]
  have hF (x : N) : x ∈ F ↔ f x = x := by
    change (∀ g : R, g • x = x) ↔ f x = x
    constructor
    · intro h
      exact h ⟨f, Subgroup.mem_zpowers f⟩
    · intro h g
      have hRle : R ≤ MulAction.stabilizer (MulAut N) x :=
        Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr h)
      exact MulAction.mem_stabilizer_iff.mp (hRle g.property)
  have hproper : F ≠ ⊤ := by
    intro h
    apply hf
    ext x
    apply (hF x).mp
    rw [h]
    exact Subgroup.mem_top x
  obtain ⟨b, hba, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (hN ▸ F.card_subgroup_dvd_card)
  have hlt : b < a := by
    refine lt_of_le_of_ne hba ?_
    intro h
    exact hproper (F.eq_top_of_card_eq (by rw [hb, h, hN]))
  have hmod := hR.card_modEq_card_fixedPoints N
  change Nat.card N ≡ Nat.card F [MOD 7] at hmod
  rw [hN, hb] at hmod
  have hgap : b + 3 ≤ a := by
    by_contra! h
    have hc : a = b + 1 ∨ a = b + 2 := by omega
    have hcop : Nat.Coprime (2 ^ b) 7 := (by decide : Nat.Coprime 2 7).pow_left b
    rcases hc with hc | hc
    · have hd := (Nat.modEq_iff_dvd' (show 2 ^ b ≤ 2 ^ a from
          Nat.pow_le_pow_right (by decide) hba)).mp hmod.symm
      rw [hc, pow_succ, Nat.mul_two, Nat.add_sub_cancel_left] at hd
      exact (by decide : ¬ 7 ∣ 2) (Nat.prime_seven.dvd_of_dvd_pow hd)
    · have hd := (Nat.modEq_iff_dvd' (show 2 ^ b ≤ 2 ^ a from
          Nat.pow_le_pow_right (by decide) hba)).mp hmod.symm
      rw [hc, pow_add] at hd
      change 7 ∣ 2 ^ b * 4 - 2 ^ b at hd
      have hd' : 7 ∣ 2 ^ b * 3 := by
        rwa [show 2 ^ b * 4 - 2 ^ b = 2 ^ b * 3 by omega] at hd
      exact (by decide : ¬ 7 ∣ 3) (hcop.symm.dvd_of_dvd_mul_left hd')
  calc
    Nat.card {x : N // f x = x} = Nat.card F :=
      Nat.card_congr (Equiv.subtypeEquivRight hF).symm
    _ = 2 ^ b := hb
    _ ≤ 2 ^ (a - 3) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem lift_seven_orbit_seeds {N I : Type} [Group N] [Finite N]
    (f : MulAut N) (w : I → N ⧸ frattini N)
    (hw : Subgroup.closure (Set.range (fun i : Fin 7 × I =>
      (frattiniQuotientMulAut N f ^ (i.1 : ℕ)) (w i.2))) = ⊤) :
    ∃ u : I → N, Subgroup.closure (Set.range (fun i : Fin 7 × I =>
      (f ^ (i.1 : ℕ)) (u i.2))) = ⊤ := by
  classical
  let q := QuotientGroup.mk' (frattini N)
  choose u hu using fun i => QuotientGroup.mk'_surjective (frattini N) (w i)
  let v (i : Fin 7 × I) := (f ^ (i.1 : ℕ)) (u i.2)
  have hq : q ∘ v = fun i : Fin 7 × I =>
      (frattiniQuotientMulAut N f ^ (i.1 : ℕ)) (w i.2) := by
    funext i
    change QuotientGroup.mk ((f ^ (i.1 : ℕ)) (u i.2)) = _
    rw [← frattiniQuotientMulAut_apply_mk, map_pow]
    exact congrArg (frattiniQuotientMulAut N f ^ (i.1 : ℕ)) (hu i.2)
  refine ⟨u, frattini_nongenerating ?_⟩
  change Subgroup.closure (Set.range v) ⊔ frattini N = ⊤
  rw [sup_comm, ← QuotientGroup.comap_map_mk' (frattini N), MonoidHom.map_closure,
    ← Set.range_comp, hq, hw, Subgroup.comap_top]

private theorem inverters_eq_of_seven_orbit_seeds {N I : Type} [Group N] {f s t : MulAut N}
    (hs : MulAut.conj s f = f⁻¹) (ht : MulAut.conj t f = f⁻¹) (u : I → N)
    (hu : Subgroup.closure (Set.range (fun i : Fin 7 × I =>
      (f ^ (i.1 : ℕ)) (u i.2))) = ⊤) (h : ∀ i, s (u i) = t (u i)) : s = t := by
  have hconj (e : MulAut N) (he : MulAut.conj e f = f⁻¹) (n : ℕ) (x : N) :
      e ((f ^ n) x) = (f⁻¹ ^ n) (e x) := by
    have heq : e * f ^ n = (f⁻¹) ^ n * e := by
      rw [← mul_inv_eq_iff_eq_mul, ← MulAut.conj_apply, map_pow, he]
    exact DFunLike.congr_fun heq x
  let L := s.toMonoidHom.eqLocus t.toMonoidHom
  have hL : Subgroup.closure (Set.range (fun i : Fin 7 × I =>
      (f ^ (i.1 : ℕ)) (u i.2))) ≤ L := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change s ((f ^ (i.1 : ℕ)) (u i.2)) = t ((f ^ (i.1 : ℕ)) (u i.2))
    rw [hconj s hs, hconj t ht, h i.2]
  apply MulEquiv.ext
  intro x
  change x ∈ L
  exact hL (hu.symm ▸ Subgroup.mem_top x)

local instance sevenHighRankPrime : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Two large rotation orbits and a rotation-fixed square bound the dihedral extension classes. -/
theorem seven_dihedral_orbit_fiber_le (N : FiniteGrp.{0}) {a r B : ℕ}
    (hN : Nat.card N = 2 ^ a) (hr : Group.rank N = r)
    (R : Sylow 7 (MulAut N)) (hR : Nat.card R ≤ B) :
    gWith (fun E => ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))) (2 ^ a * 14) ≤
      B * (2 ^ a) ^ (r - 4) * 2 ^ (a - 3) := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let X := classesWith
    (fun E => ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))) (2 ^ a * 14)
  let U (f : MulAut N) (u : Fin (r - 4) → N) : Prop :=
    Subgroup.closure (Set.range (fun i : Fin 7 × Fin (r - 4) =>
      (f ^ (i.1 : ℕ)) (u i.2))) = ⊤
  let A := {f : R // ((f : MulAut N) ^ 7 = 1 ∧ (f : MulAut N) ≠ 1) ∧
    ∃ u : Fin (r - 4) → N, U (f : MulAut N) u}
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension N E (DihedralGroup 7))
      (d : S.DihedralPrimeLifts) (a : A), (a.val : MulAut N) = S.conjAct d.rotation ∧
        cls E = x.val := by
    obtain ⟨E, ⟨_, h7, ⟨S⟩⟩, hE⟩ := x.property
    obtain ⟨T, d, hd⟩ := exists_prime_dihedral_lifts_in_sylow (p := 7) (r := a)
      (by decide) hN S R
    let f := T.conjAct d.rotation
    let s := T.conjAct d.reflection
    obtain ⟨hτ, hστ⟩ := seven_dihedral_frattini_action T d
      (order1792_rotation_action_ne_one T d h7) (IsPGroup.of_card (n := a) hN)
    let hpg := IsPGroup.of_card (p := 2) (n := a) hN
    obtain ⟨c⟩ := frattini_binary_coordinates hpg
    let V := N ⧸ frattini N
    let : IsMulCommutative V := ⟨⟨fun z v => c.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    have hsq (x : V) : x ^ 2 = 1 := by
      apply c.injective
      rw [map_pow, map_one]
      apply Multiplicative.toAdd.injective
      funext i
      change ((2 : ℕ) • Multiplicative.toAdd (c x)) i = 0
      rw [two_nsmul]
      exact CharTwo.add_self_eq_zero _
    have hV : Nat.card V = 2 ^ r := (card_frattini_quotient_two_pow_rank hpg).trans (hr ▸ rfl)
    obtain ⟨w, hw⟩ := seven_orbit_seeds_high_rank hV hsq hτ hστ
    have hpow : f ^ 7 = 1 := by change (T.conjAct d.rotation) ^ 7 = 1; rw [← map_pow, d.rotation_power, map_one]
    exact ⟨E, T, d, ⟨⟨f, hd⟩, ⟨hpow, order1792_rotation_action_ne_one T d h7⟩,
      lift_seven_orbit_seeds f w hw⟩, rfl, hE⟩
  choose E S d v hv using hrep
  let u (v : A) := v.property.2.choose
  let flat (b : A) : {z : N // (b.val : MulAut N) z = z} ↪ Fin (2 ^ (a - 3)) :=
    (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (card_seven_fixed_le hN (b.val : MulAut N)
      b.property.1.1 b.property.1.2))
  let square (x : X) : {z : N // ((v x).val : MulAut N) z = z} :=
    ⟨(d x).square, (hv x).1.symm ▸ (d x).rotation_fixes_square⟩
  let code (x : X) : A × (Fin (r - 4) → N) × Fin (2 ^ (a - 3)) :=
    (v x, fun i => (S x).conjAct (d x).reflection (u (v x) i), flat (v x) (square x))
  have hinj : Function.Injective code := by
    intro x y he
    have ha' : v x = v y := congrArg Prod.fst he
    have hr : (S x).conjAct (d x).rotation = (S y).conjAct (d y).rotation := by
      rw [← (hv x).1, ← (hv y).1, ha']
    have hs (z : X) :
        MulAut.conj ((S z).conjAct (d z).reflection) ((S z).conjAct (d z).rotation) =
          ((S z).conjAct (d z).rotation)⁻¹ := by
      rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, (d z).conjugation, map_inv]
    have hσ : (S x).conjAct (d x).reflection = (S y).conjAct (d y).reflection := by
      have hgen : U ((v x).val : MulAut N) (u (v x)) := (v x).property.2.choose_spec
      have hxy := congrArg (fun v : A × (Fin (r - 4) → N) × Fin (2 ^ (a - 3)) => v.2.1) he
      change (fun i => (S x).conjAct (d x).reflection (u (v x) i)) =
        (fun i => (S y).conjAct (d y).reflection (u (v y) i)) at hxy
      rw [← ha'] at hxy
      apply inverters_eq_of_seven_orbit_seeds (hs x) (hr.symm ▸ hs y) (u (v x))
      · rwa [← (hv x).1]
      · exact congrFun hxy
    have hsq := congrArg (fun z : A × (Fin (r - 4) → N) × Fin (2 ^ (a - 3)) => z.2.2) he
    change flat (v x) (square x) = flat (v y) (square y) at hsq
    have hback (a b : A) (hab : a = b) (z : {n : N // (a.val : MulAut N) n = n})
        (w : {n : N // (b.val : MulAut N) n = n}) (heq : flat a z = flat b w) : z.val = w.val := by
      subst b
      exact congrArg Subtype.val ((flat a).injective heq)
    have h := (d x).mulEquiv_of_same_data (d y) hr hσ (hback _ _ ha' _ _ hsq)
    exact Subtype.ext ((hv x).2.symm.trans (((cls_eq_iff _ _).2 h).trans (hv y).2))
  have hA : Nat.card A ≤ B := (Nat.card_le_card_of_injective Subtype.val
    Subtype.val_injective).trans hR
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (A × (Fin (r - 4) → N) × Fin (2 ^ (a - 3))) := Nat.card_le_card_of_injective code hinj
    _ = Nat.card A * ((2 ^ a) ^ (r - 4) * 2 ^ (a - 3)) := by simp [Nat.card_prod, Nat.card_fun, hN]
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hA

end Erdos1160

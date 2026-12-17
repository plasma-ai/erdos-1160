module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow

/-!
# Automorphisms of a characteristic subgroup and its quotient
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- An automorphism acts on a characteristic subgroup and its quotient. -/
def characteristicSubgroupQuotientMulAut {G : Type*} [Group G]
    (N : Subgroup G) [N.Characteristic] : MulAut G →* MulAut N × MulAut (G ⧸ N) :=
  (MulAut.characteristic N).prod
    { toFun := fun e => QuotientGroup.congr _ _ e (Subgroup.characteristic_iff_map_eq.mp inferInstance e)
      map_one' := by
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
        rfl
      map_mul' a b := by
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
        rfl }

/-- An automorphism fixing a finite characteristic subgroup and its quotient
pointwise has order dividing the order of the subgroup. -/
theorem pow_card_eq_one_of_characteristicSubgroupQuotientMulAut_eq_one {G : Type*} [Group G]
    (N : Subgroup G) [N.Characteristic] [Finite N] (e : MulAut G)
    (he : characteristicSubgroupQuotientMulAut N e = 1) : e ^ Nat.card N = 1 := by
  apply MulEquiv.ext
  intro x
  have hq : (↑(e x) : G ⧸ N) = x := by
    have h := congrArg Prod.snd he
    exact DFunLike.congr_fun h (QuotientGroup.mk x)
  let d : N := ⟨e x / x, QuotientGroup.eq_iff_div_mem.mp hq⟩
  have hfix : e (d : G) = d := by
    have h := congrArg Prod.fst he
    exact congrArg Subtype.val (DFunLike.congr_fun h d)
  have hx : (d : G) * x = e x := div_mul_cancel _ _
  have hpow (k : ℕ) : (e ^ k) x = (d : G) ^ k * x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' e k, MulAut.mul_apply, ih, map_mul, map_pow, hfix, ← hx, pow_succ, mul_assoc]
  have hd : (d : G) ^ Nat.card N = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := d))
  rw [hpow, hd, one_mul, MulAut.one_apply]

/-- When the characteristic subgroup is a finite p-group, the kernel of the
combined action on that subgroup and its quotient is a p-group. -/
theorem isPGroup_ker_characteristicSubgroupQuotientMulAut {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (N : Subgroup G) [N.Characteristic] [Finite N]
    (hN : IsPGroup p N) : IsPGroup p (characteristicSubgroupQuotientMulAut N).ker := by
  obtain ⟨k, hk⟩ := hN.exists_card_eq
  intro e
  refine ⟨k, Subtype.ext ?_⟩
  change (e : MulAut G) ^ p ^ k = 1
  rw [← hk]
  exact pow_card_eq_one_of_characteristicSubgroupQuotientMulAut_eq_one N e e.property

/-- If the characteristic subgroup has odd order, a Sylow two-subgroup of
the automorphism group embeds into the product of two Sylow two-subgroups
provided by the subgroup and quotient actions. -/
theorem exists_sylow_two_mulAut_embedding {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Characteristic] (hN : Odd (Nat.card N)) (S : Sylow 2 (MulAut G)) :
    ∃ A : Sylow 2 (MulAut N), ∃ B : Sylow 2 (MulAut (G ⧸ N)),
      ∃ f : S →* A × B, Function.Injective f := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite (MulAut (G ⧸ N)) :=
    Finite.of_injective (fun a : MulAut (G ⧸ N) => (a : (G ⧸ N) → (G ⧸ N)))
      DFunLike.coe_injective
  let φ := characteristicSubgroupQuotientMulAut N
  have hker : IsPGroup (Nat.card N) φ.ker := by
    intro e
    refine ⟨1, Subtype.ext ?_⟩
    change (e : MulAut G) ^ (Nat.card N) ^ 1 = 1
    rw [pow_one]
    exact pow_card_eq_one_of_characteristicSubgroupQuotientMulAut_eq_one N e e.property
  have hinj : Function.Injective (φ.domRestrict S.toSubgroup) := by
    rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot]
    exact hker.disjoint_of_coprime S.isPGroup' (Nat.coprime_two_right.mpr hN)
  let φN := (MonoidHom.fst (MulAut N) (MulAut (G ⧸ N))).comp φ
  let φQ := (MonoidHom.snd (MulAut N) (MulAut (G ⧸ N))).comp φ
  obtain ⟨A, hA⟩ := (S.isPGroup'.map φN).exists_le_sylow
  obtain ⟨B, hB⟩ := (S.isPGroup'.map φQ).exists_le_sylow
  let fN : S →* A := (φN.domRestrict S.toSubgroup).codRestrict A
    (fun x => hA (Subgroup.mem_map_of_mem φN x.property))
  let fQ : S →* B := (φQ.domRestrict S.toSubgroup).codRestrict B
    (fun x => hB (Subgroup.mem_map_of_mem φQ x.property))
  refine ⟨A, B, fN.prod fQ, fun a b h => hinj (Prod.ext ?_ ?_)⟩
  · exact congrArg (fun x : A × B => (x.1 : MulAut N)) h
  · exact congrArg (fun x : A × B => (x.2 : MulAut (G ⧸ N))) h

end Erdos1160

/-- info: 'Erdos1160.isPGroup_ker_characteristicSubgroupQuotientMulAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isPGroup_ker_characteristicSubgroupQuotientMulAut

/-- info: 'Erdos1160.exists_sylow_two_mulAut_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_sylow_two_mulAut_embedding

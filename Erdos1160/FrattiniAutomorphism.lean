module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Rank
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Automorphisms of a Frattini quotient

The kernel of the map to automorphisms of the Frattini quotient acts freely
on tuples of lifts of a generating set. This gives a divisibility bound and
shows that the kernel is a p-group when the original group is a p-group.
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- An automorphism induces an automorphism of the Frattini quotient. -/
def frattiniQuotientMulAut (G : Type*) [Group G] :
    MulAut G →* MulAut (G ⧸ frattini G) where
  toFun e := QuotientGroup.congr _ _ e (Subgroup.characteristic_iff_map_eq.mp inferInstance e)
  map_one' := by
    ext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) q
    rfl
  map_mul' a b := by
    ext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) q
    rfl

@[simp]
theorem frattiniQuotientMulAut_apply_mk {G : Type*} [Group G] (e : MulAut G) (x : G) :
    frattiniQuotientMulAut G e (QuotientGroup.mk x) = QuotientGroup.mk (e x) := rfl

private def quotientFiberEquiv {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (y : G) :
    {x : G // (x : G ⧸ N) = y} ≃ N where
  toFun x := ⟨x.val / y, QuotientGroup.eq_iff_div_mem.mp x.property⟩
  invFun x := ⟨x.val * y, QuotientGroup.eq_iff_div_mem.mpr (by simp [x.property])⟩
  left_inv x := Subtype.ext (div_mul_cancel x.val y)
  right_inv x := Subtype.ext (mul_div_cancel_right x.val y)

/-- The order of the kernel of the Frattini quotient action divides the
number of tuples of lifts of a generating set of minimum size. -/
theorem card_ker_frattiniQuotientMulAut_dvd (G : Type*) [Group G] [Finite G] :
    Nat.card (frattiniQuotientMulAut G).ker ∣ Nat.card (frattini G) ^ Group.rank G := by
  classical
  let N := frattini G
  let K := (frattiniQuotientMulAut G).ker
  obtain ⟨S, hcard, hS⟩ := Group.rank_spec G
  let T := (s : S) → {x : G // (x : G ⧸ N) = s.val}
  have hgen (t : T) : Subgroup.closure (Set.range fun s => (t s).val) = ⊤ := by
    let H := Subgroup.closure (Set.range fun s => (t s).val)
    suffices H ⊔ N = ⊤ from frattini_nongenerating this
    apply top_unique
    rw [← hS, Subgroup.closure_le]
    intro y hy
    let s : S := ⟨y, hy⟩
    have hdiff : y / (t s).val ∈ N :=
      QuotientGroup.eq_iff_div_mem.mp (t s).property.symm
    have hy' : (t s).val ∈ H := Subgroup.subset_closure ⟨s, rfl⟩
    change y ∈ H ⊔ N
    simpa only [div_mul_cancel] using
      (H ⊔ N).mul_mem ((le_sup_right : N ≤ H ⊔ N) hdiff) ((le_sup_left : H ≤ H ⊔ N) hy')
  have hfix (k : K) (x : G) : (↑((k : MulAut G) x) : G ⧸ N) = x := by
    have he := DFunLike.congr_fun (MonoidHom.mem_ker.mp k.property) (QuotientGroup.mk x)
    exact he
  let act (k : K) (t : T) : T :=
    fun s => ⟨(k : MulAut G) (t s).val, (hfix k _).trans (t s).property⟩
  let : MulAction K T :=
    { smul := act
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have hfree (t : T) : stabilizer K t = ⊥ := by
    apply eq_bot_iff.mpr
    intro k hk
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    have he : (k : MulAut G).toMonoidHom = (1 : MulAut G).toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense (hgen t)
      rintro y ⟨s, rfl⟩
      exact congrArg Subtype.val (congrFun (mem_stabilizer_iff.mp hk) s)
    exact MulEquiv.ext (fun x => DFunLike.congr_fun he x)
  have hT : Nat.card T = Nat.card N ^ Group.rank G := by
    rw [Nat.card_pi]
    simp_rw [Nat.card_congr (quotientFiberEquiv N _), Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, hcard]
  change Nat.card K ∣ _
  rw [← hT, Nat.card_congr (selfEquivOrbitsQuotientProd hfree), Nat.card_prod]
  exact dvd_mul_left _ _

/-- For a finite p-group, the kernel of its Frattini quotient action is a p-group. -/
theorem isPGroup_ker_frattiniQuotientMulAut {p : ℕ} [Fact p.Prime]
    (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) :
    IsPGroup p (frattiniQuotientMulAut G).ker := by
  obtain ⟨a, ha⟩ := (hG.to_subgroup (frattini G)).exists_card_eq
  have hd := card_ker_frattiniQuotientMulAut_dvd G
  rw [ha, ← pow_mul] at hd
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow (Fact.out (p := p.Prime))).mp hd
  exact IsPGroup.of_card hb

end Erdos1160

/-- info: 'Erdos1160.card_ker_frattiniQuotientMulAut_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_ker_frattiniQuotientMulAut_dvd

/-- info: 'Erdos1160.isPGroup_ker_frattiniQuotientMulAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isPGroup_ker_frattiniQuotientMulAut

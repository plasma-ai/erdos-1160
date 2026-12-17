module

public import Erdos1160.Classes
public import Erdos1160.PrimeCubeChart
public import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.PGroup

/-!
# Counting central groups with elementary abelian quotient

A quotient isomorphism supplies two lifts. The kernel is cyclic of prime
order, so the two lift powers and their commutator take one residue each.
-/

@[expose] public section

namespace Erdos1160

/-- A group that admits central coordinates over a prime-square plane. -/
def HasPrimeCubeChart (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ a b c : Fin p, Nonempty (PrimeCubeChart p a b c G)

/-- A central quotient of order `p ^ 2` with two cyclic factors gives
a chart determined by three residues. -/
theorem hasPrimeCubeChart_of_elementary_quotient {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = p ^ 3)
    (f : G →* Multiplicative (ZMod p × ZMod p)) (hf : Function.Surjective f)
    (hker : Nat.card f.ker = p) (hcentral : f.ker ≤ Subgroup.center G) :
    HasPrimeCubeChart p G := by
  classical
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  have hpdiv : p ∣ Nat.card f.ker := by rw [hker]
  obtain ⟨z₀, hz₀⟩ := exists_prime_orderOf_dvd_card' (G := f.ker) p hpdiv
  let z : G := z₀
  have hzord : orderOf z = p := (Subgroup.orderOf_coe z₀).trans hz₀
  have hzpow : z ^ p = 1 := hzord ▸ pow_orderOf_eq_one z
  have hzcentral (t : G) : Commute z t := (Subgroup.mem_center_iff.mp (hcentral z₀.property) t).symm
  have hzpowers : Subgroup.zpowers z = f.ker :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z₀.property)
      (by rw [Nat.card_zpowers, hzord, hker])
  have hrepr {u : G} (hu : u ∈ f.ker) : ∃ k : Fin p, z ^ (k : ℕ) = u := by
    have hzfin : IsOfFinOrder z := isOfFinOrder_of_finite z
    have hmem := hzfin.mem_zpowers_iff_mem_range_orderOf.mp (hzpowers ▸ hu)
    obtain ⟨k, hk, hku⟩ := Finset.mem_image.mp hmem
    exact ⟨⟨k, by simpa [hzord] using hk⟩, hku⟩
  obtain ⟨x, hx⟩ := hf (Multiplicative.ofAdd (1, 0))
  obtain ⟨y, hy⟩ := hf (Multiplicative.ofAdd (0, 1))
  have hxp : x ^ p ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_pow, hx]
    change p • ((1, 0) : ZMod p × ZMod p) = 0
    ext <;> simp [nsmul_eq_mul]
  have hyp : y ^ p ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_pow, hy]
    change p • ((0, 1) : ZMod p × ZMod p) = 0
    ext <;> simp [nsmul_eq_mul]
  let u := y * x * (x * y)⁻¹
  have hu : u ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    change f (y * x * (x * y)⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_mul, mul_comm (f y) (f x), mul_inv_cancel]
  obtain ⟨a, ha⟩ := hrepr hxp
  obtain ⟨b, hb⟩ := hrepr hyp
  obtain ⟨c, hc⟩ := hrepr hu
  have hyx : y * x = z ^ (c : ℕ) * x * y := by
    rw [hc]
    simp [u, mul_assoc]
  refine ⟨a, b, c, ⟨⟨x, y, z, hzcentral, hzpow, ha.symm, hb.symm, hyx, ?_⟩⟩⟩
  let := Fintype.ofFinite G
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro g
    let v : ZMod p × ZMod p := Multiplicative.toAdd (f g)
    let i : Fin p := ⟨v.1.val, ZMod.val_lt _⟩
    let j : Fin p := ⟨v.2.val, ZMod.val_lt _⟩
    have heq : f (x ^ (i : ℕ) * y ^ (j : ℕ)) = f g := by
      rw [map_mul, map_pow, map_pow, hx, hy]
      change (i : ℕ) • (1, 0) + (j : ℕ) • (0, 1) = v
      apply Prod.ext <;> simp [i, j, nsmul_eq_mul]
    let w := (x ^ (i : ℕ) * y ^ (j : ℕ))⁻¹ * g
    have hw : w ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    obtain ⟨k, hk⟩ := hrepr hw
    refine ⟨(i, j, k), ?_⟩
    rw [primeCubeWord, hk]
    simp [w, mul_assoc]
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG, Nat.card_prod, Nat.card_prod,
      Nat.card_fin]
    simp [pow_succ, mul_assoc]

/-- At most `p ^ 3` classes are described by the three residue coordinates. -/
theorem gWith_primeCubeChart_le {p : ℕ} (hp : 0 < p) :
    gWith (fun G => HasPrimeCubeChart p G) (p ^ 3) ≤ p ^ 3 := by
  classical
  let X := classesWith (fun G => HasPrimeCubeChart p G) (p ^ 3)
  let Code := Fin p × Fin p × Fin p
  have hrep (x : X) : ∃ (G : FiniteGrp.{0}) (k : Code),
      Nonempty (PrimeCubeChart p k.1 k.2.1 k.2.2 G) ∧ cls G = x.val := by
    obtain ⟨G, ⟨-, a, b, c, h⟩, hcls⟩ := x.property
    exact ⟨G, (a, b, c), h, hcls⟩
  choose G code hchart hcls using hrep
  have hinj : Function.Injective code := by
    intro x y h
    have hs : Nonempty (PrimeCubeChart p (code y).1 (code y).2.1 (code y).2.2 (G x)) := h ▸ hchart x
    obtain ⟨S⟩ := hs
    obtain ⟨T⟩ := hchart y
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr (S.mulEquiv hp T)).trans (hcls y)))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card Code := Nat.card_le_card_of_injective code hinj
    _ = _ := by simp [Code, pow_succ, mul_assoc]

end Erdos1160

/-- info: 'Erdos1160.gWith_primeCubeChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_primeCubeChart_le

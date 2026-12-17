module

public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Nontrivial homomorphisms from a group of prime-square order

A nontrivial homomorphism to a group of prime order is surjective.
If the source is cyclic, a lift of a target generator generates the source.
Otherwise the source splits as the kernel times a cyclic lift.
-/

@[expose] public section

namespace Erdos1160

private theorem surjective_of_ne_one_of_prime_card {Q R : Type*}
    [Group Q] [Group R] [Finite R] {p : ℕ} (hp : p.Prime) (hR : Nat.card R = p)
    {f : Q →* R} (hf : f ≠ 1) : Function.Surjective f := by
  apply MonoidHom.range_eq_top.mp
  apply f.range.eq_top_of_card_eq
  rcases (Nat.dvd_prime hp).mp (hR ▸ f.range.card_subgroup_dvd_card) with h | h
  · exact (hf (MonoidHom.range_eq_bot_iff.mp (f.range.eq_bot_of_card_eq h))).elim
  · exact h.trans hR.symm

private theorem card_ker_of_prime_sq_surjection {Q R : Type*}
    [Group Q] [Finite Q] [Group R] [Finite R] {p : ℕ} (hp : p.Prime)
    (hQ : Nat.card Q = p ^ 2) (hR : Nat.card R = p)
    {f : Q →* R} (hf : Function.Surjective f) : Nat.card f.ker = p := by
  have h := Subgroup.card_ker_mul_card_range f
  rw [MonoidHom.range_eq_top.mpr hf, Subgroup.card_top, hR, hQ, pow_two] at h
  exact Nat.eq_of_mul_eq_mul_right hp.pos h

private theorem orderOf_lift_of_cyclic_prime_sq {Q R : Type*}
    [CommGroup Q] [Finite Q] [IsCyclic Q] [Group R] [Finite R] {p : ℕ} (hp : p.Prime)
    (hQ : Nat.card Q = p ^ 2) (hR : Nat.card R = p)
    {f : Q →* R} (hf : Function.Surjective f) {x : Q} (hx : f x ≠ 1) :
    orderOf x = p ^ 2 := by
  let P := (powMonoidHom p : Q →* Q).ker
  have hP : Nat.card P = p := by
    rw [IsCyclic.card_powMonoidHom_ker, hQ]
    exact Nat.gcd_eq_right (by rw [pow_two]; exact dvd_mul_right p p)
  have hle : f.ker ≤ P := by
    intro y hy
    change y ^ p = 1
    exact congrArg Subtype.val
      (show (⟨y, hy⟩ : f.ker) ^ p = 1 by
        rw [← card_ker_of_prime_sq_surjection hp hQ hR hf]
        exact pow_card_eq_one')
  have heq : f.ker = P := Subgroup.eq_of_le_of_card_ge hle
    ((card_ker_of_prime_sq_surjection hp hQ hR hf).trans hP.symm).ge
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp (hQ ▸ orderOf_dvd_natCard (x := x))
  have hk2 : k = 2 := by
    by_contra hne
    have hk1 : k ≤ 1 := by omega
    have hxp : x ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (he.symm ▸ (show p ^ k ∣ p by simpa using Nat.pow_dvd_pow p hk1))
    exact hx (MonoidHom.mem_ker.mp (heq.symm ▸ (show x ∈ P from hxp)))
  simpa [hk2] using he

private theorem exists_equiv_prod_of_exponent_prime {Q R : Type*}
    [CommGroup Q] [Finite Q] [Group R] [Finite R] {p : ℕ} [Fact p.Prime]
    (hQ : Nat.card Q = p ^ 2) (hR : Nat.card R = p)
    (hpow : ∀ x : Q, x ^ p = 1) (f : Q →* R) (hf : Function.Surjective f) :
    ∃ e : R × R ≃* Q, f.comp e.toMonoidHom = MonoidHom.snd R R := by
  let hp : Nat.Prime p := Fact.out
  let : IsCyclic R := isCyclic_of_prime_card hR
  obtain ⟨r, hr⟩ := IsCyclic.exists_generator (α := R)
  obtain ⟨x, hx⟩ := hf r
  let s : R →* Q := monoidHomOfForallMemZpowers hr
    (show orderOf x ∣ orderOf r by
      rw [orderOf_eq_card_of_forall_mem_zpowers hr, hR]
      exact orderOf_dvd_of_pow_eq_one (hpow x))
  have hs : f.comp s = MonoidHom.id R := (MonoidHom.eq_iff_eq_on_generator hr _ _).2 (by
    change f (s r) = r
    simpa [s] using hx)
  let u : R ≃* f.ker := mulEquivOfPrimeCardEq hR (card_ker_of_prime_sq_surjection hp hQ hR hf)
  let l : R →* Q := f.ker.subtype.comp u.toMonoidHom
  let m : R × R →* Q := l.noncommCoprod s (fun _ _ => Commute.all _ _)
  have hms (a : R × R) : f (m a) = a.2 := by
    change f (l a.1 * s a.2) = a.2
    rw [map_mul, show f (l a.1) = 1 from (u a.1).property, one_mul]
    exact DFunLike.congr_fun hs a.2
  have hm : Function.Bijective m := by
    constructor
    · intro a b hab
      have h2 : a.2 = b.2 := (hms a).symm.trans ((congrArg f hab).trans (hms b))
      have h1 : a.1 = b.1 := by
        change l a.1 * s a.2 = l b.1 * s b.2 at hab
        rw [h2] at hab
        exact u.injective (Subtype.ext (mul_right_cancel hab))
      exact Prod.ext h1 h2
    · intro y
      have hker : y * (s (f y))⁻¹ ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv,
          show f (s (f y)) = f y from DFunLike.congr_fun hs (f y), mul_inv_cancel]
      refine ⟨(u.symm ⟨_, hker⟩, f y), ?_⟩
      change (u (u.symm ⟨_, hker⟩) : Q) * s (f y) = y
      rw [u.apply_symm_apply]
      exact inv_mul_cancel_right _ _
  exact ⟨MulEquiv.ofBijective m hm, MonoidHom.ext hms⟩

/-- All nontrivial homomorphisms from a group of order p squared to a group
of order p differ by an automorphism of the domain. -/
theorem exists_mulAut_comp_eq_of_card_prime_sq {Q R : Type*}
    [Group Q] [Finite Q] [Group R] [Finite R] {p : ℕ} (hp : p.Prime)
    (hQ : Nat.card Q = p ^ 2) (hR : Nat.card R = p)
    (f g : Q →* R) (hf : f ≠ 1) (hg : g ≠ 1) :
    ∃ e : MulAut Q, f.comp e.toMonoidHom = g := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ
  let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := IsMulCommutative.is_comm.comm }
  have hfs := surjective_of_ne_one_of_prime_card hp hR hf
  have hgs := surjective_of_ne_one_of_prime_card hp hR hg
  by_cases hc : IsCyclic Q
  · let : IsCyclic Q := hc
    let : IsCyclic R := isCyclic_of_prime_card hR
    obtain ⟨r, hr⟩ := IsCyclic.exists_generator (α := R)
    have hr1 : r ≠ 1 := by
      intro hr1
      have h := orderOf_eq_card_of_forall_mem_zpowers hr
      rw [hr1, orderOf_one, hR] at h
      exact hp.ne_one h.symm
    obtain ⟨x, hx⟩ := hgs r
    obtain ⟨y, hy⟩ := hfs r
    have hxo := orderOf_lift_of_cyclic_prime_sq hp hQ hR hgs (hx.symm ▸ hr1)
    have hyo := orderOf_lift_of_cyclic_prime_sq hp hQ hR hfs (hy.symm ▸ hr1)
    have hgen {z : Q} (hz : orderOf z = p ^ 2) (a : Q) : a ∈ Subgroup.zpowers z := by
      have ht := (Subgroup.zpowers z).eq_top_of_card_eq ((Nat.card_zpowers z).trans (hz.trans hQ.symm))
      rw [ht]
      exact Subgroup.mem_top a
    let e : MulAut Q := mulEquivOfOrderOfEq (hgen hxo) (hgen hyo) (hxo.trans hyo.symm)
    refine ⟨e, (MonoidHom.eq_iff_eq_on_generator (hgen hxo) _ _).2 ?_⟩
    change f (e x) = g x
    have he : e x = y := mulEquivOfOrderOfEq_apply_gen _ _ _
    rw [he, hx, hy]
  · have hpows (x : Q) : x ^ p = 1 := by
      rw [← (not_isCyclic_iff_exponent_eq_prime hp hQ).mp hc]
      exact Monoid.pow_exponent_eq_one x
    obtain ⟨e, he⟩ := exists_equiv_prod_of_exponent_prime hQ hR hpows f hfs
    obtain ⟨d, hd⟩ := exists_equiv_prod_of_exponent_prime hQ hR hpows g hgs
    refine ⟨d.symm.trans e, ?_⟩
    ext x
    change f (e (d.symm x)) = g x
    calc
      f (e (d.symm x)) = (d.symm x).2 := DFunLike.congr_fun he _
      _ = g (d (d.symm x)) := (DFunLike.congr_fun hd _).symm
      _ = g x := congrArg g (d.apply_symm_apply x)

/-- All nontrivial homomorphisms from a group of order nine to a group of
order three differ by an automorphism of the domain. -/
theorem exists_mulAut_comp_eq_of_card_nine {Q R : Type*}
    [Group Q] [Finite Q] [Group R] [Finite R] (hQ : Nat.card Q = 9) (hR : Nat.card R = 3)
    (f g : Q →* R) (hf : f ≠ 1) (hg : g ≠ 1) :
    ∃ e : MulAut Q, f.comp e.toMonoidHom = g :=
  exists_mulAut_comp_eq_of_card_prime_sq Nat.prime_three hQ hR f g hf hg

end Erdos1160

/-- info: 'Erdos1160.exists_mulAut_comp_eq_of_card_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_mulAut_comp_eq_of_card_nine

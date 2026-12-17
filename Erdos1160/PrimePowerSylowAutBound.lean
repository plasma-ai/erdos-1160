module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.PrimeFrattini
public import Erdos1160.PrimeMatrixActionCount

/-!
# The defining-prime Sylow bound for automorphisms of a prime-power group
-/

@[expose] public section

namespace Erdos1160

private theorem choose_two_add (d s : ℕ) :
    (d + s).choose 2 = d.choose 2 + s.choose 2 + d * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsum : (d + s + 1).choose 2 = (d + s).choose 2 + (d + s) := by
      simpa only [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ (d + s) 1
    have hs : (s + 1).choose 2 = s.choose 2 + s := by
      simpa only [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ s 1
    change (d + s + 1).choose 2 = d.choose 2 + (s + 1).choose 2 + d * (s + 1)
    rw [hsum, hs, ih, Nat.mul_succ]
    omega

/-- At order p^r, the Frattini action bounds the defining-prime Sylow
subgroup of the automorphism group by p raised to r choose two. -/
theorem card_sylow_mulAut_prime_pow_le_choose_two {N : Type*} [Group N] [Finite N]
    {p r : ℕ} [Fact p.Prime] (hN : Nat.card N = p ^ r) (T : Sylow p (MulAut N)) :
    Nat.card T ≤ p ^ r.choose 2 := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  let Φ := frattini N
  let f := frattiniQuotientMulAut N
  have hp : p.Prime := Fact.out
  obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates (IsPGroup.of_card hN)
  have hQ : Nat.card (N ⧸ Φ) = p ^ d := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hd : d ≤ r := by
    have h := prime_frattini_dimension_dvd_card e
    rw [hN] at h
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h
  have hΦ : Nat.card Φ = p ^ (r - d) := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos d)
    calc
      Nat.card Φ * p ^ d = Nat.card N := by
        rw [← hQ]
        exact Φ.card_mul_index
      _ = p ^ (r - d) * p ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hd, hN]
  have hrank : Group.rank N ≤ d := by
    rw [rank_eq_rank_quotient_of_le_frattini Φ le_rfl]
    exact rank_le_of_card_prime_pow (N ⧸ Φ) hp hQ
  have hker : Nat.card f.ker ≤ p ^ ((r - d) * d) := by
    calc
      _ ≤ Nat.card Φ ^ Group.rank N :=
        Nat.le_of_dvd (pow_pos Nat.card_pos _) (card_ker_frattiniQuotientMulAut_dvd N)
      _ ≤ _ := by
        rw [hΦ, pow_mul]
        exact Nat.pow_le_pow_right (pow_pos hp.pos _) hrank
  let V := Multiplicative (Fin d → ZMod p)
  let : Finite (MulAut V) :=
    Finite.of_injective (fun u : MulAut V => (u : V → V)) DFunLike.coe_injective
  let g : T →* MulAut V := ((MulAut.congr e).toMonoidHom.comp f).domRestrict T.toSubgroup
  have hgker : Nat.card g.ker ≤ Nat.card f.ker := by
    let ι : g.ker → f.ker := fun x => ⟨x.1.1, by
      have hx := MonoidHom.mem_ker.mp x.property
      change MulAut.congr e (f x.1.1) = 1 at hx
      exact MonoidHom.mem_ker.mpr ((MulAut.congr e).injective (hx.trans (map_one _).symm))⟩
    exact Nat.card_le_card_of_injective ι (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => (z : MulAut N)) h)))
  have hgP : IsPGroup p g.range := T.isPGroup'.of_surjective g.rangeRestrict
    g.rangeRestrict_surjective
  obtain ⟨S, hS⟩ := hgP.exists_le_sylow
  have hgrange : Nat.card g.range ≤ p ^ d.choose 2 := by
    rw [← card_sylow_mulAut_prime_coordinates S]
    exact Nat.card_le_card_of_injective (Subgroup.inclusion hS) (Subgroup.inclusion_injective hS)
  have hcost : (r - d) * d + d.choose 2 ≤ r.choose 2 := by
    have h := choose_two_add d (r - d)
    rw [Nat.add_sub_of_le hd] at h
    rw [mul_comm (r - d) d]
    omega
  calc
    Nat.card T = Nat.card g.ker * Nat.card g.range := (Subgroup.card_ker_mul_card_range g).symm
    _ ≤ p ^ ((r - d) * d) * p ^ d.choose 2 := Nat.mul_le_mul (hgker.trans hker) hgrange
    _ ≤ p ^ r.choose 2 := by rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos hcost

end Erdos1160

/-- info: 'Erdos1160.card_sylow_mulAut_prime_pow_le_choose_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_mulAut_prime_pow_le_choose_two

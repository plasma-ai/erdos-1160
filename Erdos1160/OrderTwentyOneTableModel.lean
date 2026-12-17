module

public import Erdos1160.OrderTwentyOneTable
public import Erdos1160.PrimeCofactor
import Mathlib.GroupTheory.Complement

/-!
# Table coordinates for groups of order twenty-one

An order-seven generator of the normal Sylow subgroup and an order-three
complement generator give unique coordinates. The order-three generator
can be chosen to act by multiplication by one or two in the first
coordinate.
-/

@[expose] public section

namespace Erdos1160

private theorem orderTwentyOneMul_mod (c : ℕ) (x y : Fin 21) :
    (orderTwentyOneMul c x y).val % 7 =
      (x.val % 7 + c ^ (x.val / 7) * (y.val % 7)) % 7 := by
  simp only [orderTwentyOneMul, Nat.add_mul_mod_self_left, Nat.mod_mod]

private theorem orderTwentyOneMul_div (c : ℕ) (x y : Fin 21) :
    (orderTwentyOneMul c x y).val / 7 = (x.val / 7 + y.val / 7) % 3 := by
  simp only [orderTwentyOneMul]
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), zero_add]

private theorem orderTwentyOne_conj_pow {H : Type*} [Group H] {x y : H} {c : ℕ}
    (hconj : MulAut.conj y x = x ^ c) (n : ℕ) :
    MulAut.conj (y ^ n) x = x ^ (c ^ n) := by
  induction n with
  | zero => simp only [pow_zero, map_one, MulAut.one_apply, pow_one]
  | succ n ih =>
    rw [pow_succ y n, map_mul, MulAut.mul_apply, hconj, map_pow, ih, ← pow_mul, pow_succ c n]

private theorem orderTwentyOne_table_equiv_of_generators {H : Type*} [Group H] [Finite H]
    (hH : Nat.card H = 21) {x y : H} (hx : orderOf x = 7) (hy : orderOf y = 3)
    {c : ℕ} (hconj : MulAut.conj y x = x ^ c) :
    ∃ e : Fin 21 ≃ H, e 0 = 1 ∧ ∀ a b, e (orderTwentyOneMul c a b) = e a * e b := by
  have hcomp : (Subgroup.zpowers x).IsComplement' (Subgroup.zpowers y) :=
    Subgroup.isComplement'_of_coprime
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy, hH])
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy]; decide)
  let pack (a : Fin 21) : Subgroup.zpowers x × Subgroup.zpowers y :=
    (⟨x ^ (a.val % 7), Subgroup.npow_mem_zpowers _ _⟩,
      ⟨y ^ (a.val / 7), Subgroup.npow_mem_zpowers _ _⟩)
  let f (a : Fin 21) : H := x ^ (a.val % 7) * y ^ (a.val / 7)
  have hf : Function.Injective f := by
    intro a b hab
    have hpack : pack a = pack b := hcomp.1 hab
    have hX := pow_inj_mod.mp (show x ^ (a.val % 7) = x ^ (b.val % 7) from
      congrArg (fun t : Subgroup.zpowers x × Subgroup.zpowers y => (t.1 : H)) hpack)
    have hY := pow_inj_mod.mp (show y ^ (a.val / 7) = y ^ (b.val / 7) from
      congrArg (fun t : Subgroup.zpowers x × Subgroup.zpowers y => (t.2 : H)) hpack)
    simp only [hx, Nat.mod_mod] at hX
    rw [hy] at hY
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    omega
  let e : Fin 21 ≃ H :=
    Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨hf, (Nat.card_fin 21).trans hH.symm⟩)
  refine ⟨e, ?_, ?_⟩
  · change x ^ (0 % 7) * y ^ (0 / 7) = 1
    simp
  · intro a b
    have hmove : y ^ (a.val / 7) * x ^ (b.val % 7) =
        x ^ (c ^ (a.val / 7) * (b.val % 7)) * y ^ (a.val / 7) := by
      apply mul_inv_eq_iff_eq_mul.mp
      change MulAut.conj (y ^ (a.val / 7)) (x ^ (b.val % 7)) =
        x ^ (c ^ (a.val / 7) * (b.val % 7))
      rw [map_pow, orderTwentyOne_conj_pow hconj, ← pow_mul]
    have hproduct : f a * f b =
        x ^ (a.val % 7 + c ^ (a.val / 7) * (b.val % 7)) * y ^ (a.val / 7 + b.val / 7) := by
      calc
        _ = x ^ (a.val % 7) * ((y ^ (a.val / 7) * x ^ (b.val % 7)) * y ^ (b.val / 7)) := by
          simp only [f, mul_assoc]
        _ = _ := by
          rw [hmove, pow_add x, pow_add y]
          simp only [mul_assoc]
    have hmod₇ (n : ℕ) : x ^ (n % 7) = x ^ n := by rw [← hx, pow_mod_orderOf]
    have hmod₃ (n : ℕ) : y ^ (n % 3) = y ^ n := by rw [← hy, pow_mod_orderOf]
    change x ^ ((orderTwentyOneMul c a b).val % 7) * y ^ ((orderTwentyOneMul c a b).val / 7) = f a * f b
    rw [orderTwentyOneMul_mod, orderTwentyOneMul_div, hmod₇, hmod₃, hproduct]

/-- Every group of order twenty-one admits one of the two normalized
multiplication tables, with the identity at label zero. -/
theorem exists_orderTwentyOne_table_equiv (H : Type*) [Group H] [Finite H]
    (hH : Nat.card H = 21) :
    ∃ c : ℕ, (c = 1 ∨ c = 2) ∧ ∃ e : Fin 21 ≃ H, e 0 = 1 ∧
      ∀ x y, e (orderTwentyOneMul c x y) = e x * e y := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcount (d : ℕ) (hd : d ∣ 3) (hm : d ≡ 1 [MOD 7]) : d = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact h
    · exact ((by decide : ¬ (3 : ℕ) ≡ 1 [MOD 7]) (h ▸ hm)).elim
  obtain ⟨P, hPn, hP⟩ := exists_normal_prime_of_unique_sylow_count Nat.prime_seven
    (by decide : (7 : ℕ).Coprime 3) hcount (show Nat.card H = 7 * 3 from hH)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hH]; decide)
  have hxH : orderOf (x : H) = 7 := (Subgroup.orderOf_coe x).trans hx
  have hgen : Subgroup.zpowers (x : H) = P :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.property)
      (by rw [Nat.card_zpowers, hxH, hP])
  have hconj : MulAut.conj y (x : H) ∈ Subgroup.zpowers (x : H) := by
    rw [hgen]
    exact hPn.conj_mem _ x.property y
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite (x : H)).mem_powers_iff_mem_zpowers.mpr hconj)
  let c := k % 7
  have hc : c < 7 := Nat.mod_lt _ (by decide)
  have hact : MulAut.conj y (x : H) = (x : H) ^ c := by
    rw [show c = k % orderOf (x : H) from by rw [hxH], pow_mod_orderOf]
    exact hk.symm
  have hy3 : y ^ 3 = 1 := hy ▸ pow_orderOf_eq_one y
  have hcube : (x : H) = (x : H) ^ (c ^ 3) := by
    have h := orderTwentyOne_conj_pow hact 3
    rwa [hy3, map_one, MulAut.one_apply] at h
  have hresidue : c ^ 3 % 7 = 1 := by
    have h := pow_inj_mod.mp (hcube.symm.trans (pow_one (x : H)).symm)
    rwa [hxH] at h
  have hclasses : ∀ d : Fin 7, d.val ^ 3 % 7 = 1 →
      d.val = 1 ∨ d.val = 2 ∨ d.val = 4 := by decide +kernel
  have hc_cases : c = 1 ∨ c = 2 ∨ c = 4 := hclasses ⟨c, hc⟩ hresidue
  rcases hc_cases with h | h | h
  · exact ⟨1, Or.inl rfl, orderTwentyOne_table_equiv_of_generators hH hxH hy (h ▸ hact)⟩
  · exact ⟨2, Or.inr rfl, orderTwentyOne_table_equiv_of_generators hH hxH hy (h ▸ hact)⟩
  · have hy' : orderOf (y ^ 2) = 3 := by rw [orderOf_pow y, hy]; decide
    have hpow : (x : H) ^ (c ^ 2) = (x : H) ^ 2 := by
      apply pow_inj_mod.mpr
      rw [h, hxH]; decide
    exact ⟨2, Or.inr rfl, orderTwentyOne_table_equiv_of_generators hH hxH hy'
      ((orderTwentyOne_conj_pow hact 2).trans hpow)⟩

end Erdos1160

/-- info: 'Erdos1160.exists_orderTwentyOne_table_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_orderTwentyOne_table_equiv

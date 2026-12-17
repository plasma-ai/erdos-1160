module

public import Erdos1160.SylowCore
import Mathlib.Data.Set.Card

@[expose] public section

namespace Erdos1160

/-- When distinct Sylow subgroups intersect trivially, every nonidentity
element of prime-power order contributes to exactly one Sylow subgroup. -/
theorem card_nonidentity_prime_power_order_eq_sylow_mul_pred
    {G : Type*} [Group G] [Finite G] {p k : ℕ} [Fact p.Prime]
    (hcard : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p ^ k)
    (hti : ∀ {P Q : Sylow p G} {x : G}, x ≠ 1 → x ∈ (P : Subgroup G) →
      x ∈ (Q : Subgroup G) → P = Q) :
    Nat.card {x : G // x ≠ 1 ∧ orderOf x ∣ p ^ k} =
      Nat.card (Sylow p G) * (p ^ k - 1) := by
  classical
  let A := Σ P : Sylow p G, {x : P // x ≠ 1}
  let f (x : A) : {x : G // x ≠ 1 ∧ orderOf x ∣ p ^ k} :=
    ⟨x.2.1, fun hx => x.2.2 (Subtype.ext hx),
      hcard x.1 ▸ (x.1 : Subgroup G).orderOf_dvd_natCard x.2.1.property⟩
  have hinj : Function.Injective f := by
    rintro ⟨P, x⟩ ⟨Q, y⟩ he
    have hxy : (x.1 : G) = (y.1 : G) := congrArg Subtype.val he
    have hPQ : P = Q := hti (fun hx => x.2 (Subtype.ext hx)) x.1.2 (hxy.symm ▸ y.1.2)
    subst Q
    exact congrArg (Sigma.mk P) (Subtype.ext (Subtype.ext hxy))
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx, hpow⟩
    have hP : IsPGroup p (Subgroup.zpowers x) :=
      IsPGroup.of_card_dvd_pow (Nat.card_zpowers x ▸ hpow)
    obtain ⟨P, hle⟩ := hP.exists_le_sylow
    exact ⟨⟨P, ⟨⟨x, hle (Subgroup.mem_zpowers x)⟩, fun he => hx (congrArg Subtype.val he)⟩⟩, rfl⟩
  have hA : Nat.card A = Nat.card (Sylow p G) * (p ^ k - 1) := by
    have hlocal (P : Sylow p G) : Nat.card {x : P // x ≠ 1} = p ^ k - 1 := by
      let s : Set P := {1}
      have h := Set.ncard_compl s
      rw [Set.ncard_singleton, hcard P] at h
      exact h
    let : Fintype (Sylow p G) := Fintype.ofFinite _
    let (P : Sylow p G) : Fintype {x : P // x ≠ 1} := Fintype.ofFinite _
    rw [show A = (Σ P : Sylow p G, {x : P // x ≠ 1}) from rfl,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [← Nat.card_eq_fintype_card, hlocal]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm.trans hA

/-- If the Sylow `q`-subgroups meet trivially and are as numerous as the
full `p`-part of the order, every Sylow `p`-subgroup consists of exactly the
elements left after removing the nonidentity `q`-elements. -/
theorem subsingleton_sylow_of_card_sylow_eq_full_cofactor
    {G : Type*} [Group G] [Finite G] {p q a b : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hG : Nat.card G = p ^ a * q ^ b)
    (hcount : Nat.card (Sylow q G) = p ^ a)
    (hti : ∀ {P Q : Sylow q G} {x : G}, x ≠ 1 → x ∈ (P : Subgroup G) →
      x ∈ (Q : Subgroup G) → P = Q) :
    Subsingleton (Sylow p G) := by
  classical
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hndp : ¬ p ∣ q ^ b := fun h =>
    hpq (((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
  have hndq : ¬ q ∣ p ^ a := fun h =>
    hpq (((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one).symm
  have hp' (P : Sylow p G) : Nat.card (P : Subgroup G) = p ^ a :=
    (sylow_card_index_of_card_eq_prime_pow_mul P hG hndp).1
  have hq' (Q : Sylow q G) : Nat.card (Q : Subgroup G) = q ^ b :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (hG.trans (mul_comm _ _)) hndq).1
  let s : Set G := {x | x ≠ 1 ∧ orderOf x ∣ q ^ b}
  have hcard : s.ncard = p ^ a * (q ^ b - 1) :=
    (card_nonidentity_prime_power_order_eq_sylow_mul_pred hq' hti).trans (by rw [hcount])
  have hadd := Set.ncard_add_ncard_compl s
  rw [hcard, hG] at hadd
  have hmul : p ^ a * (q ^ b - 1) + p ^ a = p ^ a * q ^ b := calc
    _ = p ^ a * ((q ^ b - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = _ := by rw [Nat.sub_add_cancel (pow_pos hq.pos _)]
  have hremain : (sᶜ).ncard = p ^ a := by omega
  have hcop : Nat.Coprime (p ^ a) (q ^ b) := ((Nat.coprime_primes hp hq).2 hpq).pow _ _
  have hident (P : Sylow p G) : (P : Set G) = sᶜ := by
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · intro x hx hbad
      have hd := (P : Subgroup G).orderOf_dvd_natCard hx
      rw [hp' P] at hd
      have h := Nat.dvd_gcd hd hbad.2
      rw [hcop.gcd_eq_one, Nat.dvd_one] at h
      exact hbad.1 (orderOf_eq_one_iff.mp h)
    · show (sᶜ).ncard ≤ Nat.card (P : Subgroup G)
      rw [hremain, hp' P]
  exact ⟨fun P Q => Sylow.ext (SetLike.coe_injective ((hident P).trans (hident Q).symm))⟩

end Erdos1160

/-- info: 'Erdos1160.card_nonidentity_prime_power_order_eq_sylow_mul_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_nonidentity_prime_power_order_eq_sylow_mul_pred

/-- info: 'Erdos1160.subsingleton_sylow_of_card_sylow_eq_full_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.subsingleton_sylow_of_card_sylow_eq_full_cofactor

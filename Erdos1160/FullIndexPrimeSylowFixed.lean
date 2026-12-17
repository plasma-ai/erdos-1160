module

public import Erdos1160.PrimeCofactor
import all Erdos1160.FullIndexPrimeSylowCount
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.GroupWithZero.Action.End

/-!
# A fixed Sylow subgroup in a transfer complement

A prime-power action fixes a Sylow subgroup when the number of such
subgroups is prime to the acting prime. Two fixed-point congruences can
then force the action on the entire complement to be trivial.
-/

@[expose] public section

open CategoryTheory MulAction
open scoped Pointwise

namespace Erdos1160

/-- If a fixed-point congruence forces a stable Sylow subgroup to be fixed
pointwise, its order divides the order of the full fixed subgroup. -/
theorem sylow_card_dvd_fixed_points_of_congruence {A N : Type*} [Group A] [Group N] [Finite N]
    [MulDistribMulAction A N] {p q a k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hA : IsPGroup p A) (hN : Nat.card N = q ^ a * k) (hqk : ¬ q ∣ k)
    (hpk : ¬ p ∣ k)
    (hfix : ∀ d : ℕ, d ∣ q ^ a → d ≡ q ^ a [MOD p] → d = q ^ a) :
    q ^ a ∣ Nat.card (FixedPoints.subgroup A N) := by
  let R : Sylow q N := default
  have hR := sylow_card_index_of_card_eq_prime_pow_mul R hN hqk
  have hnot : ¬ p ∣ Nat.card (Sylow q N) := fun h => hpk (h.trans (hR.2 ▸ R.card_dvd_index))
  obtain ⟨Q, hQ⟩ := hA.nonempty_fixed_point_of_prime_not_dvd_card (Sylow q N) hnot
  have hQcard := (sylow_card_index_of_card_eq_prime_pow_mul Q hN hqk).1
  have hmem (b : A) (x : Q) : b • (x : N) ∈ (Q : Subgroup N) := by
    have hs : b • (Q : Subgroup N) = (Q : Subgroup N) := congrArg Sylow.toSubgroup (hQ b)
    rw [← hs]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ x.property
  let : SMul A Q := ⟨fun b x => ⟨b • (x : N), hmem b x⟩⟩
  let : MulDistribMulAction A Q :=
    Subtype.coe_injective.mulDistribMulAction (Q : Subgroup N).subtype (fun _ _ => rfl)
  let B := FixedPoints.subgroup A Q
  have hBmod : Nat.card Q ≡ Nat.card B [MOD p] := hA.card_modEq_card_fixedPoints Q
  have hBcard := hfix (Nat.card B) (hQcard ▸ B.card_subgroup_dvd_card)
    (hQcard ▸ hBmod.symm)
  have hB : B = ⊤ := B.eq_top_of_card_eq (hBcard.trans hQcard.symm)
  have hQF : (Q : Subgroup N) ≤ FixedPoints.subgroup A N := by
    intro x hx
    have hxB : (⟨x, hx⟩ : Q) ∈ B := by rw [hB]; exact Subgroup.mem_top _
    intro b
    exact congrArg (fun y : Q => (y : N)) (hxB b)
  exact hQcard ▸ Subgroup.card_dvd_of_le hQF

/-- Fixed-point congruences on a stable Sylow subgroup and the whole group
force an action to be trivial. -/
theorem prime_action_eq_one_of_sylow_fixed {A N : Type*} [Group A] [Group N] [Finite N]
    {p m q a k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (φ : A →* MulAut N) (hA : IsPGroup p A) (hN : Nat.card N = m)
    (hm : 0 < m) (hmq : m = q ^ a * k) (hqk : ¬ q ∣ k) (hpk : ¬ p ∣ k)
    (hqfix : ∀ d : Fin (q ^ a + 1), d.val ∣ q ^ a → d.val ≡ q ^ a [MOD p] → d.val = q ^ a)
    (hmfix : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ m [MOD p] → q ^ a ∣ d.val → d.val = m) :
    φ = 1 := by
  let : MulDistribMulAction A N := MulDistribMulAction.compHom N φ
  let F := FixedPoints.subgroup A N
  have hFq : q ^ a ∣ Nat.card F :=
    sylow_card_dvd_fixed_points_of_congruence hA (hN.trans hmq) hqk hpk
      fun d hd he => hqfix ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (pow_pos (Fact.out : q.Prime).pos _) hd)⟩ hd he
  have hFdiv : Nat.card F ∣ m := hN ▸ F.card_subgroup_dvd_card
  have hFmod : Nat.card F ≡ m [MOD p] := hN ▸ (hA.card_modEq_card_fixedPoints N).symm
  have hFcard := hmfix ⟨Nat.card F, Nat.lt_succ_of_le (Nat.le_of_dvd hm hFdiv)⟩ hFdiv hFmod hFq
  have hF : F = ⊤ := F.eq_top_of_card_eq (hFcard.trans hN.symm)
  ext c x
  have hx : x ∈ F := by rw [hF]; exact Subgroup.mem_top _
  exact hx c

/-- The full-index split is trivial if a fixed Sylow subgroup excludes all
proper divisors for the fixed subgroup of the entire complement. -/
theorem g_prime_mul_le_of_full_index_sylow_fixed {p m q a k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcop : p.Coprime m) (hq : q.Prime)
    (hmq : m = q ^ a * k) (hqk : ¬ q ∣ k) (hpk : ¬ p ∣ k)
    (hcount : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD p] →
      d.val = 1 ∨ d.val = m)
    (hqfix : ∀ d : Fin (q ^ a + 1), d.val ∣ q ^ a → d.val ≡ q ^ a [MOD p] → d.val = q ^ a)
    (hmfix : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ m [MOD p] → q ^ a ∣ d.val → d.val = m) :
    g (p * m) ≤ m * g m := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hnormal (G : FiniteGrp.{0}) (hG : Nat.card G = p * m) : HasNormalPrime p G := by
    rcases prime_sylow_normal_or_full_index_split hp hcop
      (full_index_count_of_finite hm hcount) G hG with h | ⟨N, hN, φ, ⟨e⟩⟩
    · exact h
    let C := CyclicPrime p
    change (C →* MulAut N) at φ
    have hCcard : Nat.card C = p := by simp [C, CyclicPrime]
    have hC : IsPGroup p C := IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hCcard)
    have hφ := prime_action_eq_one_of_sylow_fixed φ hC hN hm hmq hqk hpk hqfix hmfix
    subst φ
    change G ≃* N ⋊[(1 : C →* MulAut N)] C at e
    let u := e.trans (SemidirectProduct.mulEquivProd (N := N) (G := C))
    let f := (MonoidHom.fst N C).comp u.toMonoidHom
    have hf : Function.Surjective f := Prod.fst_surjective.comp u.surjective
    have hprod := Subgroup.card_ker_mul_card_of_surjective hf
    rw [hN, hG] at hprod
    exact ⟨f.ker, inferInstance, Nat.eq_of_mul_eq_mul_right hm hprod⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = p * m} =
      {G : FiniteGrp.{0} | Nat.card G = p * m ∧ HasNormalPrime p G} := by
    ext G
    exact ⟨fun h => ⟨h, hnormal G h⟩, And.left⟩
  calc
    _ = gWith (HasNormalPrime p) (p * m) := by rw [g, gWith, horders]
    _ ≤ _ := normal_prime_classes_le p m hcop

/-- info: 'Erdos1160.g_prime_mul_le_of_full_index_sylow_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_prime_mul_le_of_full_index_sylow_fixed

end Erdos1160

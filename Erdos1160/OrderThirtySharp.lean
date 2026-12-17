module

public import Erdos1160.OrderThirty
public import Erdos1160.OrderFifteenCyclic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Normal Hall subgroups and a sharper count at order thirty

The normal subgroup of order five gives a normal cyclic Hall subgroup of
order fifteen. For the group count, each action on the subgroup of order
five is determined by the Sylow two subgroup of the order-six complement.
-/

@[expose] public section

namespace Erdos1160

/-- Groups of order thirty have a normal cyclic Hall subgroup of order fifteen. -/
theorem exists_normal_cyclic_fifteen_of_card_thirty {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 30) : ∃ H : Subgroup G, H.Normal ∧ Nat.card H = 15 ∧ IsCyclic H := by
  obtain ⟨N, hNnormal, hN⟩ := exists_normal_five_of_card_thirty hG
  let : N.Normal := hNnormal
  have hquot : Nat.card (G ⧸ N) = 3 * 2 := by
    rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
  obtain ⟨T, hTnormal, hT⟩ := exists_normal_prime_of_card_mul_of_lt Nat.prime_three
    (by decide : 0 < 2) (by decide) hquot
  let H := T.comap (QuotientGroup.mk' N)
  have hidx : H.index = 2 := by
    rw [T.index_comap_of_surjective (QuotientGroup.mk'_surjective N), T.index_eq_card_div, hquot, hT]
  have hH := H.card_mul_index
  rw [hidx, hG] at hH
  have hc : Nat.card H = 15 := by omega
  exact ⟨H, hTnormal.comap _, hc, isCyclic_of_card_fifteen hc⟩

private theorem card_order_six_actions_on_five_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 6) :
    Nat.card (Q →* MulAut (CyclicPrime 5)) ≤ 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hC : Nat.card (CyclicPrime 5) = 5 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e : MulAut (CyclicPrime 5) ≃* (ZMod 5)ˣ :=
    cast (congrArg (fun n => MulAut (CyclicPrime 5) ≃* (ZMod n)ˣ) hC)
      (IsCyclic.mulAutMulEquiv (CyclicPrime 5))
  let P : Sylow 2 Q := default
  have hP : Nat.card P = 2 ^ 1 ∧ P.index = 3 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 3) hQ (by decide)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 2 (by rw [hP.1]; decide)
  have hgen : Subgroup.closure ({x} : Set P) = ⊤ := by
    rw [← Subgroup.zpowers_eq_closure]
    exact Subgroup.eq_top_of_le_card _ (by rw [Nat.card_zpowers, hx, hP.1]; decide)
  have hxpow : (x : Q) ^ 2 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (((Subgroup.orderOf_coe x).trans hx).dvd)
  let M := (ZMod 5)ˣ
  let B := {u : M // u ^ 2 = 1}
  let val (f : Q →* MulAut (CyclicPrime 5)) : B :=
    ⟨e (f (x : Q)), by
      rw [← map_pow, ← map_pow, hxpow, map_one, map_one]⟩
  have hval : Function.Injective val := by
    intro f g he
    let φ := e.toMonoidHom.comp f
    let ψ := e.toMonoidHom.comp g
    have he' : φ (x : Q) = ψ (x : Q) := congrArg Subtype.val he
    have hres : φ.comp (P : Subgroup Q).subtype = ψ.comp (P : Subgroup Q).subtype :=
      MonoidHom.eq_of_eqOn_dense hgen (by
        intro z hz
        have hz' : z = x := Set.mem_singleton_iff.mp hz
        subst z
        exact he')
    let δ := φ / ψ
    have hle : (P : Subgroup Q) ≤ δ.ker := by
      intro a ha
      change φ a / ψ a = 1
      exact div_eq_one.mpr (DFunLike.congr_fun hres (⟨a, ha⟩ : P))
    have h1 : Nat.card δ.range ∣ 3 := by
      rw [← Subgroup.index_ker, ← hP.2]
      exact Subgroup.index_dvd_of_le hle
    have h2 : Nat.card δ.range ∣ 4 := by
      have hM : Nat.card M = 4 := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
        decide
      rw [← hM]
      exact δ.range.card_subgroup_dvd_card
    have hr : Nat.card δ.range = 1 := Nat.dvd_one.mp (Nat.dvd_gcd h1 h2)
    have hb := δ.range.eq_bot_of_card_eq hr
    apply MonoidHom.ext
    intro a
    have ha : δ a ∈ δ.range := ⟨a, rfl⟩
    rw [hb, Subgroup.mem_bot] at ha
    exact e.injective (div_eq_one.mp ha)
  let : Finite (Q →* MulAut (CyclicPrime 5)) :=
    Finite.of_injective (fun f : Q →* MulAut (CyclicPrime 5) =>
      (f : Q → MulAut (CyclicPrime 5))) DFunLike.coe_injective
  have hB : Nat.card B ≤ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le (by decide)
  exact (Nat.card_le_card_of_injective val hval).trans hB

/-- There are at most four isomorphism classes of groups of order thirty. -/
theorem g_thirty_le_four : g 30 ≤ 4 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 30} =
      {G : FiniteGrp.{0} | Nat.card G = 30 ∧ HasNormalPrime 5 G} := by
    ext G
    exact ⟨fun h => ⟨h, exists_normal_five_of_card_thirty h⟩, And.left⟩
  calc
    g 30 = gWith (HasNormalPrime 5) 30 := by
      unfold g gWith
      rw [horders]
    _ ≤ 2 * g 6 := normal_prime_classes_le_of_actions_le 5 6 2 (by decide)
      card_order_six_actions_on_five_le
    _ ≤ 4 := Nat.mul_le_mul_left 2 (g_twice_prime_le_two Nat.prime_three (by decide))

/-- A Sylow two subgroup complements the cyclic Hall subgroup at order thirty. -/
theorem exists_cyclic_fifteen_sylow_complement_of_card_thirty {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (S : Sylow 2 G) (hG : Nat.card G = 30) :
    ∃ H : Subgroup G, H.Normal ∧ Nat.card H = 15 ∧ IsCyclic H ∧
      Nat.card S = 2 ∧ (S : Subgroup G).IsComplement' H := by
  obtain ⟨H, hN, hH, hcyc⟩ := exists_normal_cyclic_fifteen_of_card_thirty hG
  have hS : Nat.card S = 2 := by
    have hc := (sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 15) hG
      (by decide)).1
    simpa only [pow_one] using hc
  exact ⟨H, hN, hH, hcyc, hS,
    Subgroup.isComplement'_of_coprime (by rw [hS, hH, hG]) (by rw [hS, hH]; decide)⟩

/-- info: 'Erdos1160.exists_normal_cyclic_fifteen_of_card_thirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_cyclic_fifteen_of_card_thirty

/-- info: 'Erdos1160.g_thirty_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_thirty_le_four

/-- info: 'Erdos1160.exists_cyclic_fifteen_sylow_complement_of_card_thirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_cyclic_fifteen_sylow_complement_of_card_thirty

end Erdos1160

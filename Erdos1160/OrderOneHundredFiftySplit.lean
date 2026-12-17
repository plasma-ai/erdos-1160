module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.SemidirectProduct
import all Erdos1160.OrderFourAndSix
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Transfer

/-!
# Split models for groups of order one hundred fifty

Transfer across a Sylow subgroup of order two gives a normal subgroup of
order seventy-five. Its characteristic Sylow five subgroup is normal in the
full group, where it has a complement of order six.
-/

@[expose] public section

namespace Erdos1160

/-- Every group of order 150 has a normal subgroup of order twenty-five. -/
theorem exists_normal_twenty_five_of_card_one_hundred_fifty {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 150) : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let Q : Sylow 2 G := Classical.choice inferInstance
  obtain ⟨hQ, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 75)
    hG (by decide)
  have hcyc : IsCyclic Q := isCyclic_of_prime_card (by simpa only [pow_one] using hQ)
  have hmin : (Nat.card G).minFac = 2 := by rw [hG]; decide
  let hcentral := hcyc.normalizer_le_centralizer hmin
  let K := (MonoidHom.transferSylow Q hcentral).ker
  have hK : Nat.card K = 75 :=
    (MonoidHom.ker_transferSylow_isComplement' Q hcentral).index_eq_card.symm.trans hindex
  let P : Sylow 5 K := Classical.choice inferInstance
  obtain ⟨hP, hPindex⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 3) hK (by decide)
  have hd := Nat.le_of_dvd (by decide : 0 < 3) (hPindex ▸ P.card_dvd_index)
  have hmod := card_sylow_modEq_one 5 K
  change Nat.card (Sylow 5 K) % 5 = 1 % 5 at hmod
  let : Subsingleton (Sylow 5 K) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let : (P : Subgroup K).Characteristic := P.characteristic_of_normal P.normal_of_subsingleton
  refine ⟨(P : Subgroup K).map K.subtype, inferInstance, ?_⟩
  exact (Nat.card_congr ((P : Subgroup K).equivMapOfInjective K.subtype
    Subtype.val_injective).toEquiv).symm.trans hP

/-- An order-150 group has one of two kernels and one of two complements in a split model. -/
theorem order_one_hundred_fifty_models (G : FiniteGrp.{0}) (hG : Nat.card G = 150) :
    (∃ φ : Multiplicative (ZMod 6) →* MulAut (Multiplicative (ZMod 25)),
      Nonempty (G ≃* Multiplicative (ZMod 25) ⋊[φ] Multiplicative (ZMod 6))) ∨
    (∃ φ : Equiv.Perm (Fin 3) →* MulAut (Multiplicative (ZMod 25)),
      Nonempty (G ≃* Multiplicative (ZMod 25) ⋊[φ] Equiv.Perm (Fin 3))) ∨
    (∃ φ : Multiplicative (ZMod 6) →* MulAut (Multiplicative (ZMod 5 × ZMod 5)),
      Nonempty (G ≃* Multiplicative (ZMod 5 × ZMod 5) ⋊[φ] Multiplicative (ZMod 6))) ∨
    (∃ φ : Equiv.Perm (Fin 3) →* MulAut (Multiplicative (ZMod 5 × ZMod 5)),
      Nonempty (G ≃* Multiplicative (ZMod 5 × ZMod 5) ⋊[φ] Equiv.Perm (Fin 3))) := by
  obtain ⟨N, hnor, hN⟩ := exists_normal_twenty_five_of_card_one_hundred_fifty hG
  let : N.Normal := hnor
  have hindex : N.index = 6 := by
    have h := N.card_mul_index
    rw [hN, hG] at h
    omega
  have hcop : Nat.Coprime (Nat.card N) N.index := by rw [hN, hindex]; decide
  obtain ⟨K, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hK : Nat.card K = 6 := hcomp.symm.index_eq_card.symm.trans hindex
  let e := (SemidirectProduct.mulEquivSubgroup hcomp).symm
  rcases order_prime_square_models Nat.prime_five (FiniteGrp.of N) hN with h | h <;>
    obtain ⟨u⟩ := h
  all_goals
    rcases order_six_models K hK with h | h <;> obtain ⟨v⟩ := h
  · exact Or.inl ⟨_, ⟨e.trans (SemidirectProduct.congr' u v)⟩⟩
  · exact Or.inr (Or.inl ⟨_, ⟨e.trans (SemidirectProduct.congr' u v)⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, ⟨e.trans (SemidirectProduct.congr' u v)⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, ⟨e.trans (SemidirectProduct.congr' u v)⟩⟩))

/-- An action of a cyclic group is determined by the image of a generator. -/
theorem card_cyclic_action_le_mulAut {C H : Type*} [Group C] [IsCyclic C] [Group H] [Finite H] :
    Nat.card (C →* MulAut H) ≤ Nat.card (MulAut H) := by
  let : Finite (MulAut H) := Finite.of_injective (fun f : MulAut H => (f : H → H))
    DFunLike.coe_injective
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic C)
  exact Nat.card_le_card_of_injective (fun f : C →* MulAut H => f x) fun f g he =>
    (MonoidHom.eq_iff_eq_on_generator (fun t => hx ▸ Subgroup.mem_top t) f g).mpr he

/-- Actions of the order-six symmetric group are determined by two involutions. -/
theorem card_symmetric_six_actions_le {H : Type*} [Group H] [Finite H] :
    Nat.card (Equiv.Perm (Fin 3) →* H) ≤ Nat.card {x : H // x ^ 2 = 1} ^ 2 := by
  let s (i : Fin 2) : Equiv.Perm (Fin 3) := Equiv.swap i.castSucc i.succ
  have hs (i : Fin 2) : s i ^ 2 = 1 := by
    change (Equiv.swap i.castSucc i.succ) ^ 2 = 1
    rw [pow_two, Equiv.swap_mul_self]
  let f (φ : Equiv.Perm (Fin 3) →* H) (i : Fin 2) : {x : H // x ^ 2 = 1} :=
    ⟨φ (s i), by rw [← map_pow, hs, map_one]⟩
  have hf : Function.Injective f := by
    intro a b h
    apply MonoidHom.eq_of_eqOn_denseM (Equiv.Perm.mclosure_swap_castSucc_succ 2)
    rintro _ ⟨i, rfl⟩
    exact congrArg Subtype.val (congrFun h i)
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective f hf

end Erdos1160

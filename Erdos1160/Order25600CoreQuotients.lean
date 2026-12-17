module

public import Erdos1160.Order25600CoreExtensions
public import Erdos1160.SolvablePrimeSquareCoreModel
public import Erdos1160.PrimeSquareQuotientCover
public import Erdos1160.RestrictedQuotientExtensionCount
import all Erdos1160.OddExtensionFibers

/-! # Solvable groups with odd part twenty-five counted by their binary core quotient -/

@[expose] public section

open Finset

namespace Erdos1160.Order25600

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem core_model {G : Type} [Group G] [Finite G] [Group.IsSolvable G] {a p : ℕ}
    [Fact p.Prime] (P : Sylow 2 G) (hp2 : p ≠ 2) (hG : Nat.card G = 2^a * p^2) :
    ∃ u ≤ a, Nat.card P.normalCore = 2^(a-u) ∧ Nat.card (G ⧸ P.normalCore) = 2^u * p^2 ∧
      ∃ H : Subgroup (G ⧸ P.normalCore), H.Normal ∧ Nat.card H = p^2 ∧
        Subgroup.centralizer (H : Set (G ⧸ P.normalCore)) ≤ H := by
  have hp : p.Prime := Fact.out
  let Q := G ⧸ P.normalCore
  obtain ⟨u, hua, hQ, S, _, _, _, hcentral⟩ :=
    exists_selfCentralizing_prime_core_of_solvable_sylow_two_core_quotient P hp2 hG
  obtain ⟨_, _, _, T, hT⟩ :=
    exists_normal_sylow_of_solvable_prime_square_core_quotient P hp2 le_rfl hG
  let : Unique (Sylow p Q) := Sylow.unique_of_normal T hT
  let : S.toSubgroup.Normal := (Subsingleton.elim T S : T = S) ▸ hT
  have hs : Subgroup.centralizer (S.toSubgroup : Set Q) ≤ S.toSubgroup := by
    rw [S.toSubgroup.normalCore_eq_self] at hcentral
    exact hcentral
  have hnd (v : ℕ) : ¬ p ∣ 2 ^ v := by
    intro h
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
  have hS := (sylow_card_index_of_card_eq_prime_pow_mul S (hQ.trans (mul_comm _ _)) (hnd u)).1
  have hK : Nat.card P.normalCore = 2 ^ (a - u) := by
    have hprod := P.normalCore.card_mul_index
    rw [P.normalCore.index_eq_card, hQ, hG, ← mul_assoc] at hprod
    have hpow := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) hprod
    rw [← Nat.sub_add_cancel hua, pow_add] at hpow
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos u) hpow
  exact ⟨u, hua, hK, hQ, S.toSubgroup, inferInstance, hS, hs⟩

private noncomputable abbrev D (u : ℕ) := primeSquareQuotientCover 5 u (by decide)
private abbrev Quot (u : ℕ) (i : (D u).Index) :=
  (D u).kernel i ⋊[(D u).action i] (D u).complement i
private def Model (u : ℕ) (Q : FiniteGrp.{0}) := ∃ i : (D u).Index, Nonempty (Q ≃* Quot u i)
private def Family (u : ℕ) (E : FiniteGrp.{0}) :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 25*2^u ∧ Model u Q ∧ ExtensionOfKernelOrder (2^(10-u)) Q E

private theorem models_le (u : ℕ) : gWith (Model u) (25*2^u) ≤ min (g (25*2^u)) 250000 := by
  classical
  let : Finite (D u).Index := (D u).finiteIndex
  apply le_min
  · exact Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)
  · let (i : (D u).Index) : Finite (Quot u i) := Finite.of_injective
      (SemidirectProduct.equivProd : Quot u i ≃ (D u).kernel i × (D u).complement i)
      SemidirectProduct.equivProd.injective
    let f (i : (D u).Index) := cls (FiniteGrp.of (Quot u i))
    have hs : classesWith (Model u) (25*2^u) ⊆ Set.range f := by
      rintro _ ⟨Q,⟨_,i,he⟩,rfl⟩
      exact ⟨i,((cls_eq_iff Q _).mpr he).symm⟩
    exact (Set.ncard_le_ncard hs (Set.finite_range _)).trans
      ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans (D u).card_index_le)

theorem solvable_core_bound :
    gWith (fun G => Group.IsSolvable G) 25600 ≤ ∑ u : Fin 6,
      min (g (25*2^u.val)) 250000 * (g (2^(10-u.val)) * cost (10-u.val) u.val (min 3 u.val)) := by
  let F (u : Fin 6) := Family u.val
  have cover : gWith (fun G => Group.IsSolvable G) 25600 ≤ ∑ u, gWith (F u) 25600 := by
    apply gWith_le_sum_of_cover
    intro G hG hsolv
    let : Group.IsSolvable G := hsolv
    let P : Sylow 2 G := default
    obtain ⟨u,_,hK,hQ,H,hn,hH,hc⟩ := core_model P (by decide : 5 ≠ 2) (a := 10) hG
    let : H.Normal := hn
    obtain ⟨i,he⟩ := (D u).covers hQ H hH hc
    have hu := (D u).binary_le_of_nonempty ⟨i⟩
    have hu6 : u < 6 := by
      by_contra! h
      have h64 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
      omega
    refine ⟨⟨u,hu6⟩,FiniteGrp.of (G ⧸ P.normalCore),hQ.trans (mul_comm _ _),⟨i,he⟩,?_⟩
    rw [← hK]
    exact extensionOfKernelOrder_of_quotient P.normalCore (MulEquiv.refl _)
  refine cover.trans (sum_le_sum fun u _ => ?_)
  let r := 10-u.val
  let B := g (2^r) * cost r u.val (min 3 u.val)
  have hn : 2^r * (25*2^u.val) = 25600 := by
    rw [mul_comm 25, ← mul_assoc, ← pow_add, show r+u.val=10 by dsimp [r]; omega]
    decide
  have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le (Model u.val)
    (2^r) (25*2^u.val) B (fun Q _ h => by
      obtain ⟨i,⟨e⟩⟩ := h
      rw [gWith_extensionOfKernelOrder_mulEquiv e]
      exact fixed_quotient ((D u.val).action i) (by dsimp [r]; omega)
        ((D u.val).card_kernel i) ((D u.val).card_complement i) ((D u.val).rank_complement i))
  rw [hn] at h
  exact h.trans (Nat.mul_le_mul_right _ (models_le _))

end Erdos1160.Order25600

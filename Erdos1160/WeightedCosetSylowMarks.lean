module

public import Erdos1160.WeightedCosetActions
public import Erdos1160.PrimePowerSubgroupMarks
public import Erdos1160.HigmanSimsBoundedHomCount
import all Erdos1160.Order1260SimpleDivisors

/-! # Subgroup marks inside chosen Sylow subgroups -/

@[expose] public section

open Subgroup MulAction
namespace Erdos1160.WeightedCosets

variable {A : Type} [Group A] [Finite A] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

abbrev Part (P : Sylow p A) (k : ℕ) := {L : Subgroup P // Nat.card L = k}

def partMap (P : Sylow p A) {k : ℕ} (L : Part P k) : Subgroup A :=
  L.val.map P.toSubgroup.subtype

omit [Fact p.Prime] in
theorem card_part_of_full (P : Sylow p A) {k : ℕ} (h : Nat.card P = k) :
    Nat.card (Part P k) ≤ 1 := by
  apply Finite.card_le_one_iff_subsingleton.mpr
  refine ⟨fun L R => Subtype.ext ?_⟩
  exact (eq_top_of_card_eq L.val (L.property.trans h.symm)).trans (eq_top_of_card_eq R.val (R.property.trans h.symm)).symm

omit [Finite A] [Fact p.Prime] in
private theorem part_of_le (P : Sylow p A) (K : Subgroup A) {k : ℕ} (hk : Nat.card K = k)
    (hle : K ≤ P.toSubgroup) : ∃ part : Part P k, partMap P part = K :=
  ⟨⟨K.subgroupOf P.toSubgroup,(Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv).trans hk⟩,
    map_subgroupOf_eq_of_le hle⟩

private theorem normalize_part (P : Sylow p A) (K : Subgroup A) (hK : IsPGroup p K) :
    ∃ g : A, K.map (MulAut.conj g).toMonoidHom ≤ P.toSubgroup := by
  obtain ⟨V,hV⟩ := hK.exists_le_sylow
  obtain ⟨g,hg⟩ := exists_smul_eq A V P
  exact ⟨g,hg ▸ (map_mono hV : K.map _ ≤ (g • V).toSubgroup)⟩

theorem unary_part (P : Sylow p A) {a : ℕ} (K : Subgroup A) (hK : Nat.card K = p^a) :
    ∃ (g : A) (u : Part P (p^a)), partMap P u = K.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g,hg⟩ := normalize_part P K (IsPGroup.of_card hK)
  exact ⟨g,part_of_le P _ ((card_map_of_injective (MulAut.conj g).injective).trans hK) hg⟩

theorem binary_parts (P : Sylow p A) {a b : ℕ} (K : Subgroup A)
    (hK : Nat.card K = p^a * q^b) (hp : ¬ p ∣ q^b) (hq : ¬ q ∣ p^a) (hcop : Nat.Coprime (p^a) (q^b)) :
    ∃ (g : A) (u : Part P (p^a)) (V : Sylow q A) (v : Part V (q^b)),
      partMap P u ⊔ partMap V v = K.map (MulAut.conj g).toMonoidHom := by
  let B : Sylow p K := default
  let C : Sylow q K := default
  let T := B.toSubgroup.map K.subtype
  let U := C.toSubgroup.map K.subtype
  have hT : Nat.card T = p^a := (card_map_of_injective K.subtype_injective).trans
    (sylow_card_index_of_card_eq_prime_pow_mul B hK hp).1
  have hU : Nat.card U = q^b := (card_map_of_injective K.subtype_injective).trans
    (sylow_card_index_of_card_eq_prime_pow_mul C (hK.trans (Nat.mul_comm _ _)) hq).1
  have hgen : T ⊔ U = K := eq_of_le_of_card_ge (sup_le (map_subtype_le _) (map_subtype_le _))
    (hK ▸ Nat.le_of_dvd Nat.card_pos (hcop.mul_dvd_of_dvd_of_dvd
      (hT ▸ card_dvd_of_le (show T ≤ T ⊔ U from le_sup_left))
      (hU ▸ card_dvd_of_le (show U ≤ T ⊔ U from le_sup_right))))
  obtain ⟨g,hg⟩ := normalize_part P T (B.isPGroup'.map K.subtype)
  let f := (MulAut.conj g).toMonoidHom
  obtain ⟨u,hu⟩ := part_of_le P (T.map f) ((card_map_of_injective (MulAut.conj g).injective).trans hT) hg
  obtain ⟨V,hV⟩ := ((C.isPGroup'.map K.subtype).map f).exists_le_sylow
  obtain ⟨v,hv⟩ := part_of_le V (U.map f) ((card_map_of_injective (MulAut.conj g).injective).trans hU) hV
  exact ⟨g,u,V,v,by rw [hu,hv,← Subgroup.map_sup,hgen]⟩

end Erdos1160.WeightedCosets

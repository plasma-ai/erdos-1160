module

public import Erdos1160.IndexPrimeSubgroupMark
public import Erdos1160.SubgroupMarksTwoGenerators
import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

open Subgroup Equiv

namespace Erdos1160

/-- An embedded p-subgroup of index p in an ambient Sylow can be marked by a homomorphism kernel. -/
theorem gWith_simple_le_index_prime_sylow_two_generators_of_mark_dvd {A : Type} [Group A] [Finite A]
    {n p q u a : ℕ} (hp : p.Prime) (hq : q.Prime) (hqG : q ∣ n)
    (hu : ∀ G : FiniteGrp.{0}, Nat.card G = n → ∀ P : Sylow p G, Nat.card P = u)
    (hV : ∀ V : Sylow p A, Nat.card V = p ^ a)
    (hmin : (p ^ a).minFac = p) (hidx : p ^ a / u = p)
    (ht : ∀ d ∈ n.divisors, u ∣ d → d < n → (n / d ≤ 32 → n ∣ (n / d).factorial) → d < u * q * q)
    (hfaith : ∀ G : FiniteGrp.{0}, IsSimpleGroup G → Nat.card G = n →
      ∃ f : G →* A, Function.Injective f) :
    gWith (fun G => IsSimpleGroup G) n ≤ (p ^ a / (p - 1)) * Nat.card {z : A // orderOf z = q} ^ 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let V : Sylow p A := default
  let B := {T : Subgroup V // T.index = p}
  let M (t : B) : Subgroup A := t.val.map V.toSubgroup.subtype
  apply (gWith_simple_le_subgroup_marks_two_generators_of_mark_dvd hq hqG M ht ?_).trans
    (Nat.mul_le_mul_right _ (card_index_prime_subgroups_le hp (hV V) hmin))
  intro G hi hG
  obtain ⟨f, hf⟩ := hfaith G hi hG
  let P : Sylow p G := default
  let D := P.toSubgroup.map f
  obtain ⟨U, hU⟩ := (P.isPGroup'.map f).exists_le_sylow
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A U V
  let j := (MulAut.conj a).toMonoidHom.comp f
  have hj : Function.Injective j := (MulAut.conj a).injective.comp hf
  let W := P.toSubgroup.map j
  have hWV : W ≤ V.toSubgroup := by
    rw [← ha]
    change P.toSubgroup.map ((MulAut.conj a).toMonoidHom.comp f) ≤ U.toSubgroup.map (MulAut.conj a).toMonoidHom
    rw [← Subgroup.map_map]
    exact Subgroup.map_mono hU
  let T := W.subgroupOf V.toSubgroup
  have hT : Nat.card T = u := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hWV).toEquiv).trans
    ((Subgroup.card_map_of_injective hj).trans (hu G hG P))
  have hiT : T.index = p := by rw [Subgroup.index_eq_card_div, hV, hT, hidx]
  exact ⟨P.toSubgroup, hu G hG P, j, hj, ⟨T, hiT⟩, (Subgroup.map_subgroupOf_eq_of_le hWV).symm⟩

/-- Use the index-prime mark when the order test holds for all proper divisors. -/
theorem gWith_simple_le_index_prime_sylow_two_generators {A : Type} [Group A] [Finite A]
    {n p q u a : ℕ} (hp : p.Prime) (hq : q.Prime) (hqG : q ∣ n)
    (hu : ∀ G : FiniteGrp.{0}, Nat.card G = n → ∀ P : Sylow p G, Nat.card P = u)
    (hV : ∀ V : Sylow p A, Nat.card V = p ^ a)
    (hmin : (p ^ a).minFac = p) (hidx : p ^ a / u = p)
    (ht : ∀ d ∈ n.divisors, d < n → (n / d ≤ 32 → n ∣ (n / d).factorial) → d < u * q * q)
    (hfaith : ∀ G : FiniteGrp.{0}, IsSimpleGroup G → Nat.card G = n →
      ∃ f : G →* A, Function.Injective f) :
    gWith (fun G => IsSimpleGroup G) n ≤ (p ^ a / (p - 1)) * Nat.card {z : A // orderOf z = q} ^ 2 :=
  gWith_simple_le_index_prime_sylow_two_generators_of_mark_dvd hp hq hqG hu hV hmin hidx
    (fun d hd _ => ht d hd) hfaith

theorem exists_embedding_perm_of_le {G : Type} [Group G] {d e : ℕ} (hd : d ≤ e)
    (h : ∃ f : G →* Perm (Fin d), Function.Injective f) :
    ∃ f : G →* Perm (Fin e), Function.Injective f := by
  classical
  obtain ⟨f, hf⟩ := h
  let v := Fin.castLEEmb hd
  exact ⟨(Perm.viaEmbeddingHom v).comp f, (Perm.viaEmbeddingHom_injective _).comp hf⟩

end Erdos1160

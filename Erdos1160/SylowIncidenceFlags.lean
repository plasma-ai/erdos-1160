module

public import Erdos1160.GraphIncidenceCount
public import Mathlib.GroupTheory.Sylow

/-! # Sylow flags in a transitive permutation action -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order25920

variable {G V : Type*} [Group G] [Finite G] [MulAction G V]
variable {p : ℕ} [Fact p.Prime]

omit [Finite G] [Fact p.Prime] in
/-- Conjugating a Sylow that fixes a vertex gives a Sylow fixing its translate. -/
theorem stabilizer_incidence_smul (g : G) {v : V} {P : Sylow p G}
    (h : P.toSubgroup ≤ stabilizer G v) : (g • P).toSubgroup ≤ stabilizer G (g • v) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  exact Subgroup.map_mono h

/-- Transitivity of the vertex action and Sylow conjugacy give flag transitivity. -/
theorem sylow_flags_transitive [IsPretransitive G V] {v w : V} {P Q : Sylow p G}
    (hP : P.toSubgroup ≤ stabilizer G v) (hQ : Q.toSubgroup ≤ stabilizer G w) :
    ∃ g : G, g • v = w ∧ g • P = Q := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G v w
  have hR := stabilizer_incidence_smul g hP
  let K := stabilizer G (g • v)
  obtain ⟨a,ha⟩ := exists_smul_eq K ((g • P).subtype hR) (Q.subtype hQ)
  rw [Sylow.smul_subtype] at ha
  have h := Sylow.subtype_injective ha
  exact ⟨a.val * g,by rw [mul_smul]; exact a.property,by rw [mul_smul]; exact h⟩

omit [Fact p.Prime] in
/-- Restriction identifies the ambient Sylow subgroups contained in K with
the Sylow subgroups of K when they have the same order. -/
theorem card_sylow_inside {K : Subgroup G} (size : ∀ (P : Sylow p G) (Q : Sylow p K),
    Nat.card P = Nat.card Q) :
    {P : Sylow p G | P.toSubgroup ≤ K}.ncard = Nat.card (Sylow p K) := by
  let restrict (P : {P : Sylow p G | P.toSubgroup ≤ K}) := P.val.subtype P.property
  apply Nat.card_congr (Equiv.ofBijective restrict ?_)
  constructor
  · exact fun _ _ he => Subtype.ext (Sylow.subtype_injective he)
  · intro Q
    obtain ⟨P,hP⟩ := (Q.isPGroup'.map K.subtype).exists_le_sylow
    have he : Q.toSubgroup.map K.subtype = P.toSubgroup := eq_of_le_of_card_ge hP
      ((size P Q).trans (card_map_of_injective K.subtype_injective).symm).le
    have hPK : P.toSubgroup ≤ K := he ▸ map_subtype_le Q.toSubgroup
    refine ⟨⟨P,hPK⟩,Sylow.ext ?_⟩
    change P.toSubgroup.subgroupOf K = Q.toSubgroup
    rw [← he]
    exact comap_map_eq_self_of_injective K.subtype_injective _

omit [Fact p.Prime] in
/-- If each local Sylow is maximal then two distinct point stabilizers of
equal size cannot contain two distinct ambient Sylow subgroups. -/
theorem sylow_incidence_linear (distinct : Function.Injective (stabilizer G : V → Subgroup G))
    (cards : ∀ v w : V, Nat.card (stabilizer G v) = Nat.card (stabilizer G w))
    (maximal : ∀ (v : V) (P : Sylow p (stabilizer G v)), IsCoatom P.toSubgroup)
    {v w : V} {P Q : Sylow p G} (hne : v ≠ w) (hvP : P.toSubgroup ≤ stabilizer G v)
    (hwP : P.toSubgroup ≤ stabilizer G w) (hvQ : Q.toSubgroup ≤ stabilizer G v)
    (hwQ : Q.toSubgroup ≤ stabilizer G w) : P = Q := by
  let K := stabilizer G v
  let L := stabilizer G w
  let T := L.subgroupOf K
  have proper : T ≠ ⊤ := fun he => hne (distinct (eq_of_le_of_card_ge
    (subgroupOf_eq_top.mp he) (cards w v).le))
  have eqT (R : Sylow p G) (hv : R.toSubgroup ≤ K) (hw : R.toSubgroup ≤ L) :
      (R.subtype hv).toSubgroup = T := by
    have hle : (R.subtype hv).toSubgroup ≤ T := fun _ hx => hw hx
    exact eq_of_le_of_not_lt hle (fun h => proper ((maximal v _).2 _ h))
  exact Sylow.subtype_injective (Sylow.ext ((eqT P hvP hwP).trans (eqT Q hvQ hwQ).symm))

end Erdos1160.Order25920

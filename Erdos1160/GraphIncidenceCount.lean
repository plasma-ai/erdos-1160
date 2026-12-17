module

public import Erdos1160.GraphIncidence

/-! # Counting the two endpoints of an edge in the Sylow incidence graph -/

@[expose] public section

open MulAction

namespace Erdos1160.Order25920

variable {G V E : Type*} [Group G] [MulAction G V] [MulAction G E]
    {I : V → E → Prop}

theorem incidentGraph_two [Finite V] [Finite E] [IsPretransitive G E]
    (hV : Nat.card V = 80) (hE : Nat.card E = 160)
    (four : ∀ v, {e | I v e}.ncard = 4)
    (hinv : ∀ (g : G) {v e}, I v e → I (g • v) (g • e))
    (e : E) : {v | I v e}.ncard = 2 := by
  classical
  let F := Σ v : V, {f : E // I v f}
  let T := Σ f : E, {v : V // I v f}
  let swap : F ≃ T :=
    { toFun := fun p => ⟨p.2.val,⟨p.1,p.2.property⟩⟩
      invFun := fun p => ⟨p.2.val,⟨p.1,p.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have const (f : E) : Nat.card {v : V // I v f} = {v | I v e}.ncard := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G e f
    let act : {v : V // I v e} ≃ {v : V // I v (g • e)} :=
      { toFun := fun v => ⟨g • v.val,hinv g v.property⟩
        invFun := fun w => ⟨g⁻¹ • w.val,by simpa only [inv_smul_smul] using hinv g⁻¹ w.property⟩
        left_inv := fun v => Subtype.ext (inv_smul_smul g v.val)
        right_inv := fun w => Subtype.ext (smul_inv_smul g w.val) }
    exact Nat.card_congr act.symm
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  have h4 (v : V) : Nat.card {f : E // I v f} = 4 := four v
  have h := Nat.card_congr swap
  change Nat.card (Σ v : V, {f : E // I v f}) = Nat.card (Σ f : E, {v : V // I v f}) at h
  simp only [Nat.card_sigma,h4,const,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Nat.card_eq_fintype_card,hV,hE] at h
  omega

/-- A faithful action with the Sylow incidence counts gives a proper subgroup
of index at most 40, including when its associated graph is disconnected. -/
theorem small_index_of_incidence [Finite G] [Finite V] [Finite E] [IsPretransitive G V]
    [IsPretransitive G E] [FaithfulSMul G V] (hG : Nat.card G = 25920)
    (hV : Nat.card V = 80) (hE : Nat.card E = 160)
    (four : ∀ v, {e | I v e}.ncard = 4)
    (linear : ∀ {v w e f}, v ≠ w → I v e → I w e → I v f → I w f → e = f)
    (hinv : ∀ (g : G) {v e}, I v e → I (g • v) (g • e))
    (flags : ∀ {v w e f}, I v e → I w f → ∃ g : G, g • v = w ∧ g • e = f) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ 40 := by
  by_contra! large
  have two := incidentGraph_two hV hE four hinv
  let := incidentGraph_preserves hinv
  let := incidentGraph_arcs two hinv flags
  have reg := incidentGraph_four two four linear
  obtain ⟨r⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card V)).1
  obtain ⟨v,hv⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (by rw [reg]; decide : 0 < ((incidentGraph I).neighborSet r).ncard)
  have conn := preconnected_of_no_small_index large hV (show (incidentGraph I).Adj r v from hv)
  obtain ⟨H,hH⟩ := index_two_of_order25920_graph conn reg hV hG
  have hp : H ≠ ⊤ := by rintro rfl; simp at hH
  exact (large H hp).not_ge (by omega)

end Erdos1160.Order25920

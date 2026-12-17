module

public import Erdos1160.ElementarySylowOrbits
import all Erdos1160.SylowIncidenceCosets

/-! # Selecting a degree-40 action with unique Sylow-fixed points -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order25920

variable {G V : Type*} [Group G] [Finite G] [MulAction G V] [Finite V]

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- For a transitive action, double counting Sylow flags relates the local
Sylow count to the number of points fixed by an ambient Sylow. -/
theorem sylow_fixed_flag_product [IsPretransitive G V] (v : V) (S : Sylow 3 G) :
    Nat.card V * {Q : Sylow 3 G | Q.toSubgroup ≤ stabilizer G v}.ncard =
      Nat.card (Sylow 3 G) * {w : V | S.toSubgroup ≤ stabilizer G w}.ncard := by
  classical
  let I (w : V) (Q : Sylow 3 G) := Q.toSubgroup ≤ stabilizer G w
  let F := Σ w : V, {Q : Sylow 3 G // I w Q}
  let T := Σ Q : Sylow 3 G, {w : V // I w Q}
  let swap : F ≃ T :=
    { toFun := fun p => ⟨p.2.val,⟨p.1,p.2.property⟩⟩
      invFun := fun p => ⟨p.2.val,⟨p.1,p.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have modV (w : V) : Nat.card {Q : Sylow 3 G // I w Q} = {Q | I v Q}.ncard := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G v w
    let e : {Q : Sylow 3 G // I v Q} ≃ {Q : Sylow 3 G // I (g • v) Q} :=
      { toFun := fun q => ⟨g • q.val,stabilizer_incidence_smul g q.property⟩
        invFun := fun q => ⟨g⁻¹ • q.val,by simpa only [inv_smul_smul] using stabilizer_incidence_smul g⁻¹ q.property⟩
        left_inv := fun q => Subtype.ext (inv_smul_smul g q.val)
        right_inv := fun q => Subtype.ext (smul_inv_smul g q.val) }
    exact Nat.card_congr e.symm
  have modE (Q : Sylow 3 G) : Nat.card {w : V // I w Q} = {w | I w S}.ncard := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G S Q
    let e : {w : V // I w S} ≃ {w : V // I w (g • S)} :=
      { toFun := fun w => ⟨g • w.val,stabilizer_incidence_smul g w.property⟩
        invFun := fun w => ⟨g⁻¹ • w.val,by simpa only [inv_smul_smul] using stabilizer_incidence_smul g⁻¹ w.property⟩
        left_inv := fun w => Subtype.ext (inv_smul_smul g w.val)
        right_inv := fun w => Subtype.ext (smul_inv_smul g w.val) }
    exact Nat.card_congr e.symm
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (Sylow 3 G)
  have h := Nat.card_congr swap
  change Nat.card (Σ w : V, {Q : Sylow 3 G // I w Q}) = Nat.card (Σ Q : Sylow 3 G, {w : V // I w Q}) at h
  simpa only [Nat.card_sigma,modV,modE,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Nat.card_eq_fintype_card] using h

/-- Above 40 ambient Sylows, a transitive degree-40 action gives each
Sylow exactly one fixed point. In particular the ambient count is 160. -/
theorem forty_action_local_flags [IsPretransitive G V] (hG : Nat.card G = 25920)
    (hV : Nat.card V = 40) (gt : 40 < Nat.card (Sylow 3 G)) :
    (∀ v : V, ∃ S : Sylow 3 G, S.toSubgroup ≤ stabilizer G v) ∧
    (∀ (S : Sylow 3 G) (v w : V), S.toSubgroup ≤ stabilizer G v →
      S.toSubgroup ≤ stabilizer G w → v = w) := by
  have localCount (v : V) : {S : Sylow 3 G | S.toSubgroup ≤ stabilizer G v}.ncard = 1 ∨
      {S : Sylow 3 G | S.toSubgroup ≤ stabilizer G v}.ncard = 4 := by
    let K := stabilizer G v
    have i : K.index = 40 := (index_stabilizer_of_transitive G v).trans hV
    have k := K.card_mul_index
    rw [i,hG] at k
    have size : Nat.card K = 648 := by omega
    have eq := card_sylow_inside (K := K) (p := 3) (fun P Q => by
      rw [P.card_eq_multiplicity,Q.card_eq_multiplicity,hG,size]
      decide +kernel)
    rw [eq]
    let T : Sylow 3 K := default
    have idx : T.index = 8 := by
      rw [T.toSubgroup.index_eq_card_div,T.card_eq_multiplicity,size]
      decide +kernel
    have dvd := T.card_dvd_index
    rw [idx] at dvd
    have cert : ∀ c ∈ (8 : ℕ).divisors, c ≡ 1 [MOD 3] → c = 1 ∨ c = 4 := by decide +kernel
    exact cert _ (Nat.mem_divisors.mpr ⟨dvd,by decide⟩) (card_sylow_modEq_one 3 K)
  constructor
  · intro v
    have c := localCount v
    exact (Set.ncard_pos (Set.toFinite {Q : Sylow 3 G | Q.toSubgroup ≤ stabilizer G v})).mp (by omega)
  · intro S v w hv hw
    have hn : S.index = 320 := by
      rw [S.toSubgroup.index_eq_card_div,S.card_eq_multiplicity,hG]
      decide +kernel
    have dvd := S.card_dvd_index
    rw [hn] at dvd
    have cert : ∀ k ∈ (320 : ℕ).divisors, 40 < k → k ≡ 1 [MOD 3] → k = 64 ∨ k = 160 := by decide +kernel
    have choices := cert _ (Nat.mem_divisors.mpr ⟨dvd,by decide⟩) gt (card_sylow_modEq_one 3 G)
    have prod := sylow_fixed_flag_product v S
    rw [hV] at prod
    have one : {v : V | S.toSubgroup ≤ stabilizer G v}.ncard = 1 := by
      rcases choices with h | h <;> rw [h] at prod <;>
        rcases localCount v with k | k <;> rw [k] at prod <;> omega
    obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp one
    have vm : v ∈ {u : V | S.toSubgroup ≤ stabilizer G u} := hv
    have wm : w ∈ {u : V | S.toSubgroup ≤ stabilizer G u} := hw
    rw [hx,Set.mem_singleton_iff] at vm wm
    exact vm.trans wm.symm

end Erdos1160.Order25920

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.Divisors
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# The graph on the 35 conjugate lines
-/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160

/-- A block with two incident vertices joins its endpoints. -/
def order2520LineGraph {X Y : Type*} (inc : X → Y → Prop) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ b, inc x b ∧ inc y b
  symm := ⟨fun _ _ ⟨h, b, hx, hy⟩ => ⟨h.symm, b, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- In a linear incidence relation with two endpoints per block, the neighbors
of a vertex are precisely its incident blocks. -/
theorem order2520_incident_blocks_equiv {X Y : Type*} (inc : X → Y → Prop)
    (htwo : ∀ b x, inc x b → ∃! y, y ≠ x ∧ inc y b)
    (hlin : ∀ x y, x ≠ y → ∀ b c, inc x b → inc y b → inc x c → inc y c → b = c)
    (x : X) : Nonempty ({b // inc x b} ≃ (order2520LineGraph inc).neighborSet x) := by
  classical
  let f (b : {b // inc x b}) : (order2520LineGraph inc).neighborSet x :=
    ⟨(htwo b.val x b.property).choose, (htwo b.val x b.property).choose_spec.1.1.symm,
      b.val, b.property, (htwo b.val x b.property).choose_spec.1.2⟩
  have hi : Function.Injective f := by
    intro b c h
    have he := congrArg (fun v : (order2520LineGraph inc).neighborSet x => v.val) h
    apply Subtype.ext
    exact hlin x (f b).val (f b).property.1 b.val c.val b.property
      (htwo b.val x b.property).choose_spec.1.2 c.property (he ▸ (htwo c.val x c.property).choose_spec.1.2)
  have hs : Function.Surjective f := by
    rintro ⟨y, hxy, b, hx, hy⟩
    exact ⟨⟨b, hx⟩, Subtype.ext (((htwo b x hx).choose_spec.2 y ⟨hxy.symm, hy⟩).symm)⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩⟩

/-- A vertex-transitive graph on 35 vertices with an edge is connected when
the acting group has no subgroup of index five or seven. -/
theorem connected_of_transitive_order35 {G X : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [IsPretransitive G X] (Γ : SimpleGraph X) (hX : Nat.card X = 35)
    (ha : ∀ (g : G) (x y : X), Γ.Adj x y → Γ.Adj (g • x) (g • y))
    (x y : X) (hxy : Γ.Adj x y) (hi : ∀ H : Subgroup G, H.index ≠ 5 ∧ H.index ≠ 7) :
    Γ.Connected := by
  classical
  have action (g : G) {u v : X} (h : Γ.Reachable u v) : Γ.Reachable (g • u) (g • v) :=
    ⟨h.some.map (⟨fun a => g • a, fun {a b} hab => ha g a b hab⟩ : Γ →g Γ)⟩
  let H : Subgroup G :=
    { carrier := {g | Γ.Reachable x (g • x)}
      one_mem' := by simp
      mul_mem' := fun {a b} h1 h2 => by
        change Γ.Reachable x ((a * b) • x)
        rw [mul_smul]
        exact h1.trans (action a h2)
      inv_mem' := fun {a} h => by
        have hh := (action a⁻¹ h).symm
        simpa using hh }
  let K := stabilizer G x
  have hle : K ≤ H := by
    intro g hg
    change Γ.Reachable x (g • x)
    rw [show g • x = x from hg]
  obtain ⟨a, ha'⟩ := exists_smul_eq G x y
  have hlt : K < H := lt_of_le_of_ne hle fun he => by
    have hm : a ∈ H := (show Γ.Reachable x (a • x) from ha' ▸ hxy.reachable)
    have hfix : a • x = x := (show a ∈ K from he ▸ hm)
    exact hxy.ne (hfix.symm.trans ha')
  have hidx : K.index = 35 := (MulAction.index_stabilizer_of_transitive G x).trans hX
  have hd : H.index ∣ 35 := hidx ▸ index_dvd_of_le hle
  have hless : H.index < 35 := by
    have h := relIndex_mul_index hle
    have hr := (subgroupOf_eq_top.not.mpr hlt.not_ge)
    have hl : 1 < K.relIndex H := one_lt_index_of_ne_top hr
    rw [hidx] at h
    simpa only [Nat.one_mul, h] using
      Nat.mul_lt_mul_of_pos_right hl (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)
  have cap : ∀ i ∈ (35 : ℕ).divisors, i < 35 → i ≠ 5 → i ≠ 7 → i = 1 := by decide +kernel
  have htop := index_eq_one.mp (cap _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hless (hi H).1 (hi H).2)
  have hall (v : X) : Γ.Reachable x v := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G x v
    exact (show g ∈ H from htop ▸ mem_top g)
  let : Nonempty X := ⟨x⟩
  exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

end Erdos1160

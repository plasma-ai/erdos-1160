module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Simultaneous eigenvectors over the field with five elements

There are six lines in the plane. Checking the pairs of commuting involutions
gives two distinct lines on which both involutions act by signs.
-/

@[expose] public section

namespace Erdos1160

local notation "Plane" => ZMod 5 × ZMod 5
local notation "Columns" => Plane × Plane

def quinaryColumnsApply (a : Columns) (v : Plane) : Plane :=
  v.1 • a.1 + v.2 • a.2

private def comp (a b : Columns) : Columns :=
  (quinaryColumnsApply a b.1, quinaryColumnsApply a b.2)

private def identity : Columns := ((1, 0), (0, 1))

private def line (i : Fin 6) : Plane :=
  if i = 0 then (0, 1) else (1, ((i.val - 1 : ℕ) : ZMod 5))

private def eigenline (a : Columns) (i : Fin 6) : Prop :=
  quinaryColumnsApply a (line i) = line i ∨ quinaryColumnsApply a (line i) = -line i

private instance (a : Columns) (i : Fin 6) : Decidable (eigenline a i) := by
  unfold eigenline
  infer_instance

private abbrev Involutions := {c : Columns // comp c c = identity}

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2000000 in
private theorem find_lines :
    ∀ a b : Involutions, comp a.val b.val = comp b.val a.val →
      ∃ i j : Fin 6, i ≠ j ∧ eigenline a.val i ∧ eigenline a.val j ∧
        eigenline b.val i ∧ eigenline b.val j := by
  decide +kernel

private theorem line_det_ne_zero :
    ∀ i j : Fin 6, i ≠ j → (line i).1 * (line j).2 - (line j).1 * (line i).2 ≠ 0 := by
  decide +kernel

private theorem exists_sign_of_eigenline {a : Columns} {i : Fin 6} (h : eigenline a i) :
    ∃ u : ZMod 2, quinaryColumnsApply a (line i) =
      (if u = 0 then (1 : ZMod 5) else -1) • line i := by
  rcases h with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

/-- Two commuting involutions of the quinary plane have an ordered joint eigenbasis. -/
theorem exists_quinary_simultaneous_eigenvectors (a b : Columns)
    (ha : (quinaryColumnsApply a a.1, quinaryColumnsApply a a.2) = ((1, 0), (0, 1)))
    (hb : (quinaryColumnsApply b b.1, quinaryColumnsApply b b.2) = ((1, 0), (0, 1)))
    (hc : (quinaryColumnsApply a b.1, quinaryColumnsApply a b.2) = (quinaryColumnsApply b a.1, quinaryColumnsApply b a.2)) :
    ∃ (s : Columns) (a₀ a₁ b₀ b₁ : ZMod 2), s.1.1 * s.2.2 - s.2.1 * s.1.2 ≠ 0 ∧
      quinaryColumnsApply a s.1 = (if a₀ = 0 then (1 : ZMod 5) else -1) • s.1 ∧
      quinaryColumnsApply a s.2 = (if a₁ = 0 then (1 : ZMod 5) else -1) • s.2 ∧
      quinaryColumnsApply b s.1 = (if b₀ = 0 then (1 : ZMod 5) else -1) • s.1 ∧
      quinaryColumnsApply b s.2 = (if b₁ = 0 then (1 : ZMod 5) else -1) • s.2 := by
  obtain ⟨i, j, hij, hai, haj, hbi, hbj⟩ := find_lines ⟨a, ha⟩ ⟨b, hb⟩ hc
  obtain ⟨a₀, ha₀⟩ := exists_sign_of_eigenline hai
  obtain ⟨a₁, ha₁⟩ := exists_sign_of_eigenline haj
  obtain ⟨b₀, hb₀⟩ := exists_sign_of_eigenline hbi
  obtain ⟨b₁, hb₁⟩ := exists_sign_of_eigenline hbj
  exact ⟨(line i, line j), a₀, a₁, b₀, b₁, line_det_ne_zero i j hij, ha₀, ha₁, hb₀, hb₁⟩

end Erdos1160

module

public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Positive increments of a Sims core flag

The basis extension uses the last-vector replacement in Blackburn, Neumann and
Venkataraman, Enumeration of Finite Groups, Proposition 5.2. The formulation here
uses the successive bracket spans required by Li and Qiao, Section 2.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Submodule

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private theorem alt_apply_swap (β : V →ₗ[K] V →ₗ[K] W) (hβ : ∀ x, β x x = 0) (x y : V) :
    β x y = -β y x := by
  have h := hβ (x + y)
  simp only [LinearMap.map_add, LinearMap.add_apply, hβ, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h)

/-- Adjoining one vector contributes exactly the span of its brackets with the old subspace. -/
theorem simsBracketSpan_sup_singleton (β : V →ₗ[K] V →ₗ[K] W) (hβ : ∀ x, β x x = 0)
    (S : Submodule K V) (x : V) :
    map₂ β (S ⊔ span K {x}) (S ⊔ span K {x}) = map₂ β S S ⊔ S.map (β.flip x) := by
  rw [map₂_sup_left, map₂_sup_right, map₂_sup_right, map₂_span_singleton_eq_map_flip,
    map₂_span_singleton_eq_map, map_span, Set.image_singleton]
  simp only [hβ, span_singleton_eq_bot.mpr rfl, sup_bot_eq]
  have hcross : S.map (β x) ≤ S.map (β.flip x) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [alt_apply_swap β hβ x y]
    apply neg_mem
    exact ⟨y, hy, rfl⟩
  exact sup_eq_left.mpr (hcross.trans le_sup_right)

/-- The span of a finite list of vectors. -/
def simsListSpan (K : Type*) [Field K] [Module K V] (l : List V) : Submodule K V :=
  span K {x | x ∈ l}

@[simp] theorem simsListSpan_nil : simsListSpan K ([] : List V) = (⊥ : Submodule K V) := by
  simp [simsListSpan]

theorem simsListSpan_cons (x : V) (l : List V) :
    simsListSpan K (x :: l) = simsListSpan K l ⊔ span K {x} := by
  rw [simsListSpan, show {y | y ∈ x :: l} = insert x {y | y ∈ l} by ext; simp,
    span_insert, sup_comm, simsListSpan]

/-- A basis in reverse order, with a bracket of basis vectors witnessing every
noninitial step of its bracket span. -/
inductive SimsFlag (β : V →ₗ[K] V →ₗ[K] W) : List V → Prop where
  | nil : SimsFlag β []
  | singleton {x : V} (hx : x ≠ 0) : SimsFlag β [x]
  | cons {x a : V} {l : List V} (flag : SimsFlag β l) (ha : a ∈ l)
      (hout : β a x ∉ map₂ β (simsListSpan K l) (simsListSpan K l)) : SimsFlag β (x :: l)

private theorem simsListSpan_mem {l : List V} {x : V} (hx : x ∈ l) : x ∈ simsListSpan K l :=
  subset_span hx

private theorem simsFlag_independent_step {β : V →ₗ[K] V →ₗ[K] W}
    {l : List V} {a x : V} (ha : a ∈ l)
    (hout : β a x ∉ map₂ β (simsListSpan K l) (simsListSpan K l)) :
    x ∉ simsListSpan K l :=
  fun hx => hout (apply_mem_map₂ β (simsListSpan_mem ha) hx)

/-- The prefix span of a Sims flag has dimension equal to its number of entries. -/
theorem SimsFlag.finrank_listSpan [FiniteDimensional K V] {β : V →ₗ[K] V →ₗ[K] W}
    {l : List V} (flag : SimsFlag β l) : Module.finrank K (simsListSpan K l) = l.length := by
  induction flag with
  | nil => simp
  | singleton hx =>
    rw [simsListSpan_cons, simsListSpan_nil, bot_sup_eq, finrank_span_singleton hx]
    rfl
  | cons _ ha hout ih =>
    rw [simsListSpan_cons, finrank_sup_span_singleton (simsFlag_independent_step ha hout), ih]
    rfl

/-- The witness for a noninitial step gives a strict increment. -/
theorem simsFlag_strict_cons {β : V →ₗ[K] V →ₗ[K] W}
    {l : List V} {a x : V} (ha : a ∈ l)
    (hout : β a x ∉ map₂ β (simsListSpan K l) (simsListSpan K l)) :
    map₂ β (simsListSpan K l) (simsListSpan K l) <
      map₂ β (simsListSpan K (x :: l)) (simsListSpan K (x :: l)) := by
  have hle : simsListSpan K l ≤ simsListSpan K (x :: l) := by
    rw [simsListSpan_cons]
    exact le_sup_left
  refine lt_of_le_not_ge (map₂_le_map₂ hle hle) fun h => hout (h ?_)
  exact apply_mem_map₂ β (hle (simsListSpan_mem ha)) (simsListSpan_mem (by simp))

private theorem simsFlag_extend {β : V →ₗ[K] V →ₗ[K] W} (hβ : ∀ x, β x x = 0)
    {U : Submodule K V} {l : List V} {b a : V} (fl : SimsFlag β l) (ha : a ∈ l)
    (hb : β a b ∉ map₂ β (simsListSpan K l) (simsListSpan K l))
    (hU : simsListSpan K (b :: l) ≤ U)
    (hproper : map₂ β (simsListSpan K (b :: l)) (simsListSpan K (b :: l)) < map₂ β U U) :
    ∃ l', l'.length = (b :: l).length + 1 ∧ simsListSpan K l' ≤ U ∧ SimsFlag β l' := by
  classical
  let S := simsListSpan K (b :: l)
  let T := map₂ β S S
  have hSU : S ≤ U := hU
  have hbS : b ∈ S := simsListSpan_mem (by simp)
  have hlS : simsListSpan K l ≤ S := by
    dsimp [S]
    rw [simsListSpan_cons]
    exact le_sup_left
  by_cases hc : ∃ x ∈ U, ∃ z ∈ b :: l, β z x ∉ T
  · obtain ⟨x, hx, z, hz, hzx⟩ := hc
    refine ⟨x :: b :: l, rfl, ?_, .cons (.cons fl ha hb) hz hzx⟩
    rw [simsListSpan_cons]
    exact sup_le hSU ((span_singleton_le_iff_mem ..).mpr hx)
  · have hcross : ∀ x ∈ U, ∀ z ∈ S, β z x ∈ T := by
      intro x hx z hz
      exact (span_le (p := T.comap (β.flip x))).mpr
        (fun t ht => not_not.mp (fun h => hc ⟨x, hx, t, ht, h⟩)) hz
    obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ U, ∃ y ∈ U, β x y ∉ T := by
      by_contra! h
      exact hproper.not_ge (map₂_le.mpr h)
    obtain ⟨v, hvU, hav, hvy⟩ :
        ∃ v ∈ U, β a v ∉ map₂ β (simsListSpan K l) (simsListSpan K l) ∧ β v y ∉ T := by
      by_cases hax : β a x ∈ map₂ β (simsListSpan K l) (simsListSpan K l)
      · refine ⟨b + x, U.add_mem (hSU hbS) hx, ?_, ?_⟩
        · rw [map_add]
          exact fun h => hb (((map₂ β (simsListSpan K l) (simsListSpan K l)).add_mem_iff_left hax).mp h)
        · rw [LinearMap.map_add₂]
          exact fun h => hxy ((T.add_mem_iff_right (hcross y hy b hbS)).mp h)
      · exact ⟨x, hx, hax, hxy⟩
    have hvspan : simsListSpan K (v :: l) ≤ U := by
      rw [simsListSpan_cons]
      exact sup_le (hlS.trans hSU) ((span_singleton_le_iff_mem ..).mpr hvU)
    have hvbracket : map₂ β (simsListSpan K (v :: l)) (simsListSpan K (v :: l)) ≤ T := by
      rw [simsListSpan_cons, simsBracketSpan_sup_singleton β hβ]
      exact sup_le (map₂_le_map₂ hlS hlS)
        (by rintro _ ⟨z, hz, rfl⟩; exact hcross v hvU z (hlS hz))
    refine ⟨y :: v :: l, rfl, ?_, .cons (a := v) (.cons fl ha hav) (by simp) (fun h => hvy (hvbracket h))⟩
    rw [simsListSpan_cons]
    exact sup_le hvspan ((span_singleton_le_iff_mem ..).mpr hy)

/-- A subspace of minimum dimension with full bracket span has a Sims flag. -/
theorem exists_simsFlag_of_minimal [FiniteDimensional K V]
    (β : V →ₗ[K] V →ₗ[K] W) (hβ : ∀ x, β x x = 0)
    (U : Submodule K V) (hspan : map₂ β U U = ⊤)
    (hmin : ∀ P < U, map₂ β P P ≠ ⊤) :
    ∃ l : List V, simsListSpan K l = U ∧ SimsFlag β l := by
  classical
  by_cases hU : U = ⊥
  · exact ⟨[], by simp [hU], .nil⟩
  have hpair : ∃ x ∈ U, ∃ y ∈ U, β x y ≠ 0 := by
    by_contra! h
    have he : (⊤ : Submodule K W) ≤ ⊥ := hspan ▸ map₂_le.mpr (by simpa only [mem_bot] using h)
    exact hmin ⊥ (bot_lt_iff_ne_bot.mpr hU) (by simp [le_bot_iff.mp he])
  obtain ⟨x, hx, y, hy, hxy⟩ := hpair
  have hx₀ : x ≠ 0 := fun h => hxy (by simp [h])
  have hn : ∀ n ≤ Module.finrank K U,
      ∃ l : List V, l.length = n ∧ simsListSpan K l ≤ U ∧ SimsFlag β l := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[], rfl, by simp, .nil⟩
    | succ n ih =>
      intro hn
      obtain ⟨l, hlen, hle, hflag⟩ := ih (Nat.le_of_succ_le hn)
      have hlt : simsListSpan K l < U := lt_of_le_of_ne hle (fun he => by
        have hdim := hflag.finrank_listSpan
        rw [he, hlen] at hdim
        omega)
      have hproper : map₂ β (simsListSpan K l) (simsListSpan K l) < map₂ β U U := by
        rw [hspan]
        exact lt_top_iff_ne_top.mpr (hmin _ hlt)
      have hext : ∃ l', l'.length = l.length + 1 ∧ simsListSpan K l' ≤ U ∧ SimsFlag β l' := by
        cases hflag with
        | nil =>
          exact ⟨[x], rfl, by simpa [simsListSpan_cons, span_singleton_le_iff_mem] using hx,
            .singleton hx₀⟩
        | singleton =>
          refine ⟨[y, x], rfl, ?_, .cons (a := x) (.singleton hx₀) (by simp) ?_⟩
          · simp only [simsListSpan_cons, simsListSpan_nil, bot_sup_eq]
            exact sup_le ((span_singleton_le_iff_mem ..).mpr hx) ((span_singleton_le_iff_mem ..).mpr hy)
          · simpa [simsListSpan_cons, map₂_span_singleton_eq_map, map_span,
              Set.image_singleton, hβ] using hxy
        | cons fl ha hb => exact simsFlag_extend hβ fl ha hb hle hproper
      simpa only [hlen, Nat.succ_eq_add_one] using hext
  obtain ⟨l, hl, hle, hflag⟩ := hn _ le_rfl
  exact ⟨l, eq_of_le_of_finrank_le hle (by rw [hflag.finrank_listSpan, hl]), hflag⟩

/-- A spanning alternating pairing admits a Sims flag on a least-dimensional core. -/
theorem exists_simsFlag [FiniteDimensional K V]
    (β : V →ₗ[K] V →ₗ[K] W) (hβ : ∀ x, β x x = 0)
    (hspan : map₂ β ⊤ ⊤ = ⊤) :
    ∃ l : List V, SimsFlag β l ∧ map₂ β (simsListSpan K l) (simsListSpan K l) = ⊤ ∧
      ∀ U : Submodule K V, map₂ β U U = ⊤ → l.length ≤ Module.finrank K U := by
  classical
  let P (n : ℕ) := ∃ U : Submodule K V, Module.finrank K U = n ∧ map₂ β U U = ⊤
  have hP : ∃ n, P n := ⟨_, ⊤, rfl, hspan⟩
  obtain ⟨U, hdim, hU⟩ := Nat.find_spec hP
  have hmin (U' : Submodule K V) (hU' : map₂ β U' U' = ⊤) :
      Nat.find hP ≤ Module.finrank K U' := Nat.find_min' hP ⟨U', rfl, hU'⟩
  obtain ⟨l, hl, hflag⟩ := exists_simsFlag_of_minimal β hβ U hU (fun A hA h =>
    (not_lt_of_ge (hmin A h)) (hdim ▸ finrank_lt_finrank_of_lt hA))
  refine ⟨l, hflag, hl ▸ hU, fun U' hU' => ?_⟩
  rw [← hflag.finrank_listSpan, hl, hdim]
  exact hmin U' hU'

/-- The span of the first `k` entries in the forward order. -/
def simsPrefix (K : Type*) [Field K] [Module K V] (l : List V) (k : ℕ) : Submodule K V :=
  simsListSpan K (l.reverse.take k).reverse

/-- The generator in position `i` in the forward order. -/
def simsGenerator (l : List V) (i : Fin l.length) : V :=
  l.reverse[i.val]'(by simp)

theorem simsGenerator_mem_prefix (l : List V) (i : Fin l.length) {k : ℕ} (hi : i.val < k) :
    simsGenerator l i ∈ simsPrefix K l k := by
  apply simsListSpan_mem
  rw [List.mem_reverse, List.mem_take_iff_getElem]
  exact ⟨i.val, Nat.lt_min.mpr ⟨hi, by simp⟩, rfl⟩

theorem simsPrefix_succ (l : List V) (i : Fin l.length) :
    simsPrefix K l (i.val + 1) = simsPrefix K l i.val ⊔ span K {simsGenerator l i} := by
  have hi : i.val < l.reverse.length := by simp
  rw [simsPrefix, List.take_succ_eq_append_getElem hi, List.reverse_append,
    List.reverse_singleton, List.singleton_append, simsListSpan_cons]
  rfl

@[simp] theorem simsPrefix_zero (l : List V) : simsPrefix K l 0 = ⊥ := by
  simp [simsPrefix]

@[simp] theorem simsPrefix_length (l : List V) : simsPrefix K l l.length = simsListSpan K l := by
  simp [simsPrefix, List.take_of_length_le]

theorem SimsFlag.drop {β : V →ₗ[K] V →ₗ[K] W} {l : List V} (flag : SimsFlag β l) (n : ℕ) :
    SimsFlag β (l.drop n) := by
  induction flag generalizing n with
  | nil => simpa using (SimsFlag.nil (β := β))
  | singleton hx =>
    cases n with
    | zero => exact .singleton hx
    | succ => simpa using (SimsFlag.nil (β := β))
  | cons fl ha hout ih =>
    cases n with
    | zero => exact .cons fl ha hout
    | succ n => exact ih n

/-- The prefix span of the first `k` generators has dimension `k`. -/
theorem SimsFlag.finrank_prefix [FiniteDimensional K V] {β : V →ₗ[K] V →ₗ[K] W}
    {l : List V} (flag : SimsFlag β l) {k : ℕ} (hk : k ≤ l.length) :
    Module.finrank K (simsPrefix K l k) = k := by
  rw [simsPrefix]
  have hflag : SimsFlag β (l.reverse.take k).reverse := by
    rw [List.reverse_take, List.reverse_reverse, List.length_reverse]
    exact flag.drop _
  rw [hflag.finrank_listSpan, List.length_reverse, List.length_take, List.length_reverse,
    min_eq_left hk]

private theorem simsFlag_cons_witness {β : V →ₗ[K] V →ₗ[K] W} {l : List V} {x : V}
    (flag : SimsFlag β (x :: l)) (hl : l ≠ []) :
    ∃ a ∈ l, β a x ∉ map₂ β (simsListSpan K l) (simsListSpan K l) := by
  cases flag with
  | singleton => exact (hl rfl).elim
  | cons _ ha hout => exact ⟨_, ha, hout⟩

/-- Every forward step beyond the first has a defining pair whose bracket
is outside the preceding bracket span. -/
theorem SimsFlag.exists_increment_pair {β : V →ₗ[K] V →ₗ[K] W} {l : List V}
    (flag : SimsFlag β l) (i : Fin l.length) (hi : 0 < i.val) :
    ∃ j : Fin i.val, β (simsGenerator l (Fin.castLE i.isLt.le j)) (simsGenerator l i) ∉
      map₂ β (simsPrefix K l i.val) (simsPrefix K l i.val) := by
  have hl : i.val < l.reverse.length := by simp
  let tail := (l.reverse.take i.val).reverse
  have hstep : SimsFlag β (simsGenerator l i :: tail) := by
    have he : (l.reverse.take (i.val + 1)).reverse = l.drop (l.length - (i.val + 1)) := by
      rw [List.reverse_take, List.reverse_reverse, List.length_reverse]
    have hflag : SimsFlag β (l.reverse.take (i.val + 1)).reverse := he ▸ flag.drop _
    rw [List.take_succ_eq_append_getElem hl, List.reverse_append, List.reverse_singleton,
      List.singleton_append] at hflag
    exact hflag
  have htail : tail ≠ [] := by
    have hlen : tail.length = i.val := by simp [tail]
    exact fun he => by simpa [he] using hi.trans_eq hlen.symm
  obtain ⟨a, ha, hout⟩ := simsFlag_cons_witness hstep htail
  rw [show tail = (l.reverse.take i.val).reverse from rfl, List.mem_reverse,
    List.mem_take_iff_getElem] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  exact ⟨⟨j, (Nat.lt_min.mp hj).1⟩, hout⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_simsFlag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_simsFlag

/-- info: 'Erdos1160.Higman.SimsFlag.exists_increment_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsFlag.exists_increment_pair

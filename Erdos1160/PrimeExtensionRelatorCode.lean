module

public import Erdos1160.PrimeTriangularExtension
public import Erdos1160.PrimeGroupCode

import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting power and commutator defects in prime-power quotients
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped BigOperators commutatorElement

namespace Erdos1160.PrimePresentation

variable {N E E' Q : Type*} [Group N] [Group E] [Group E'] [Group Q]
variable [Finite E] [Finite E']

/-- Words for the triangular power and commutator relations in the quotient. -/
structure PrimeRelatorWords {p n : ℕ} (t : TriangularTuple p n Q) where
  code : GroupCode p n
  power_eq : ∀ j, t.generator j ^ p = prefixWord t.generator j.isLt.le (code j).1
  commutator_eq : ∀ (j : Fin n) (i : Fin j.val),
    ⁅t.generator j, t.generator (Fin.castLE j.isLt.le i)⁆ =
      prefixWord t.generator (i.isLt.le.trans j.isLt.le) ((code j).2 i)

theorem exists_primeRelatorWords [Finite Q] {p n : ℕ} (hp : 0 < p) (t : TriangularTuple p n Q) :
    Nonempty (PrimeRelatorWords t) := by
  classical
  choose powers hpowers using fun j : Fin n =>
    t.exists_prefixWord hp j.isLt.le (t.pow_mem j)
  choose comms hcomms using fun (j : Fin n) (i : Fin j.val) =>
    t.exists_prefixWord hp (i.isLt.le.trans j.isLt.le)
      (t.comm_mem j (Fin.castLE j.isLt.le i) i.isLt)
  exact ⟨⟨fun j => (powers j, comms j), hpowers, hcomms⟩⟩

/-- One kernel element records each power defect and each commutator defect. -/
abbrev ExtensionRelatorCode (N : Type*) (n : ℕ) :=
  (j : Fin n) → N × (Fin j.val → N)

/-- The number of defect codes is the kernel order raised to the number of relations. -/
theorem card_extensionRelatorCode (N : Type*) [Finite N] (n : ℕ) :
    Nat.card (ExtensionRelatorCode N n) = Nat.card N ^ (n + 1).choose 2 := by
  have hsum : (∑ j : Fin n, (j.val + 1)) = (n + 1).choose 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      calc
        _ = n + 1 + (n + 1).choose 2 := Nat.add_comm _ _
        _ = _ := by simpa only [Nat.choose_one_right] using (Nat.choose_succ_succ (n + 1) 1).symm
  rw [Nat.card_pi]
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_succ',
    Finset.prod_pow_eq_pow_sum, hsum]

omit [Finite E] in
private theorem inl_relatorDefect_mul (S : GroupExtension N E Q) {a b : E}
    (h : S.rightHom a = S.rightHom b) : S.inl (Function.invFun S.inl (a * b⁻¹)) * b = a := by
  classical
  have hm : a * b⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  have he : S.inl (Function.invFun S.inl (a * b⁻¹)) = a * b⁻¹ := Function.invFun_eq hm
  rw [he, inv_mul_cancel_right]

/-- The kernel coordinates of the relators on chosen lifts of the quotient generators. -/
noncomputable def extensionRelatorCode {p n : ℕ} {t : TriangularTuple p n Q}
    (c : PrimeRelatorWords t) (S : GroupExtension N E Q) (x : Fin n → E) :
    ExtensionRelatorCode N n := fun j =>
  (Function.invFun S.inl (x j ^ p * (prefixWord x j.isLt.le (c.code j).1)⁻¹),
    fun i => Function.invFun S.inl (⁅x j, x (Fin.castLE j.isLt.le i)⁆ *
      (prefixWord x (i.isLt.le.trans j.isLt.le) ((c.code j).2 i))⁻¹))

omit [Finite E] in
private theorem extensionRelatorCode_power {p n : ℕ} {t : TriangularTuple p n Q}
    (c : PrimeRelatorWords t) (S : GroupExtension N E Q) (x : Fin n → E)
    (hx : ∀ j, S.rightHom (x j) = t.generator j) (j : Fin n) :
    S.inl (extensionRelatorCode c S x j).1 * prefixWord x j.isLt.le (c.code j).1 = x j ^ p := by
  apply inl_relatorDefect_mul
  rw [map_pow, hx, map_prefixWord, show S.rightHom ∘ x = t.generator from funext hx, c.power_eq]

omit [Finite E] in
private theorem extensionRelatorCode_commutator {p n : ℕ} {t : TriangularTuple p n Q}
    (c : PrimeRelatorWords t) (S : GroupExtension N E Q) (x : Fin n → E)
    (hx : ∀ j, S.rightHom (x j) = t.generator j) (j : Fin n) (i : Fin j.val) :
    S.inl ((extensionRelatorCode c S x j).2 i) *
        prefixWord x (i.isLt.le.trans j.isLt.le) ((c.code j).2 i) =
      ⁅x j, x (Fin.castLE j.isLt.le i)⁆ := by
  apply inl_relatorDefect_mul
  rw [map_commutatorElement, hx, hx, map_prefixWord,
    show S.rightHom ∘ x = t.generator from funext hx, c.commutator_eq]

/-- Equal lift actions and equal relator defect codes determine an equivalence
of extensions preserving the chosen lifts over a fixed triangular prime-power quotient. -/
theorem extension_equiv_of_eq_relatorCode_with_lifts {p n : ℕ} (hp : 0 < p) (hQ : Nat.card Q = p ^ n)
    {t : TriangularTuple p n Q} (c : PrimeRelatorWords t) (S : GroupExtension N E Q)
    (T : GroupExtension N E' Q) (x : Fin n → E) (y : Fin n → E')
    (hx : ∀ j, S.rightHom (x j) = t.generator j) (hy : ∀ j, T.rightHom (y j) = t.generator j)
    (hact : ∀ j, S.conjAct (x j) = T.conjAct (y j))
    (hcode : extensionRelatorCode c S x = extensionRelatorCode c T y) :
    ∃ e : S.Equiv T, ∀ j, e.toMulEquiv (x j) = y j := by
  let v (j : Fin n) := (x j, y j)
  let d := S.inl.prod T.inl
  have hw {k : ℕ} (hk : k ≤ n) (u : Fin k → Fin p) :
      prefixWord v hk u = (prefixWord x hk u, prefixWord y hk u) :=
    Prod.ext (map_prefixWord (MonoidHom.fst E E') v hk u)
      (map_prefixWord (MonoidHom.snd E E') v hk u)
  apply extension_equiv_of_triangular_pair_with_lifts hp hQ S T t.generator t.span_eq_top x y hx hy hact
  · intro j
    let k := (extensionRelatorCode c S x j).1
    have he : v j ^ p = d k * prefixWord v j.isLt.le (c.code j).1 := by
      rw [hw]
      apply Prod.ext (extensionRelatorCode_power c S x hx j).symm
      change y j ^ p = T.inl k * prefixWord y j.isLt.le (c.code j).1
      dsimp only [k]
      rw [hcode]
      exact (extensionRelatorCode_power c T y hy j).symm
    change v j ^ p ∈ d.range ⊔ generatorPrefix v j.val
    rw [he]
    have hD : d.range ≤ d.range ⊔ generatorPrefix v j.val := le_sup_left
    have hV : generatorPrefix v j.val ≤ d.range ⊔ generatorPrefix v j.val := le_sup_right
    exact (d.range ⊔ generatorPrefix v j.val).mul_mem
      (hD ⟨k, rfl⟩) (hV (prefixWord_mem v j.isLt.le _))
  · intro j b hb
    let i : Fin j.val := ⟨b.val, hb⟩
    let hk : i.val ≤ n := i.isLt.le.trans j.isLt.le
    let k := (extensionRelatorCode c S x j).2 i
    have he : ⁅v j, v b⁆ = d k * prefixWord v hk ((c.code j).2 i) := by
      rw [hw]
      apply Prod.ext (extensionRelatorCode_commutator c S x hx j i).symm
      change ⁅y j, y b⁆ = T.inl k * prefixWord y hk ((c.code j).2 i)
      dsimp only [k]
      rw [hcode]
      exact (extensionRelatorCode_commutator c T y hy j i).symm
    change ⁅v j, v b⁆ ∈ d.range ⊔ generatorPrefix v j.val
    rw [he]
    have hD : d.range ≤ d.range ⊔ generatorPrefix v j.val := le_sup_left
    have hV : generatorPrefix v j.val ≤ d.range ⊔ generatorPrefix v j.val := le_sup_right
    exact (d.range ⊔ generatorPrefix v j.val).mul_mem
      (hD ⟨k, rfl⟩) (hV (generatorPrefix_mono v i.isLt.le (prefixWord_mem v hk _)))

/-- Equal lift actions and equal relator defect codes determine an equivalence
of extensions over a fixed triangular prime-power quotient. -/
theorem extension_equiv_of_eq_relatorCode {p n : ℕ} (hp : 0 < p) (hQ : Nat.card Q = p ^ n)
    {t : TriangularTuple p n Q} (c : PrimeRelatorWords t) (S : GroupExtension N E Q)
    (T : GroupExtension N E' Q) (x : Fin n → E) (y : Fin n → E')
    (hx : ∀ j, S.rightHom (x j) = t.generator j) (hy : ∀ j, T.rightHom (y j) = t.generator j)
    (hact : ∀ j, S.conjAct (x j) = T.conjAct (y j))
    (hcode : extensionRelatorCode c S x = extensionRelatorCode c T y) :
    Nonempty (S.Equiv T) := by
  obtain ⟨e, _⟩ := extension_equiv_of_eq_relatorCode_with_lifts hp hQ c S T x y hx hy hact hcode
  exact ⟨e⟩

end Erdos1160.PrimePresentation

/-- info: 'Erdos1160.PrimePresentation.extension_equiv_of_eq_relatorCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimePresentation.extension_equiv_of_eq_relatorCode

/-- info: 'Erdos1160.PrimePresentation.extension_equiv_of_eq_relatorCode_with_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimePresentation.extension_equiv_of_eq_relatorCode_with_lifts

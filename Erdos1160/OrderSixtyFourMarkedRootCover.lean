module

public import Erdos1160.OrderSixtyFourMarkedRootCheck
public import Erdos1160.OrderOneHundredTwentyEightMappedRootCount

/-!
# Covering marked groups with checked order-sixty-four roots
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The target mark code and the two packed label maps. -/
structure OrderSixtyFourMarkMove (d : ℕ) where
  target : Fin (2 ^ d)
  forward : ℕ
  inverse : ℕ
  deriving Inhabited

/-- The generator words and a move for every code on the generators. -/
structure OrderSixtyFourMarkedRoot (d : ℕ) where
  words : OrderSixtyFourMarkWords d
  moves : Array (OrderSixtyFourMarkMove d)
  deriving Inhabited

namespace OrderSixtyFourMarkedRoot

/-- Read the move for a specified character code. -/
def move {d : ℕ} (r : OrderSixtyFourMarkedRoot d) (m : Fin (2 ^ d)) : OrderSixtyFourMarkMove d :=
  r.moves[m.val]!

/-- The generator words are valid and the moves send each code to a retained code. -/
def Checked {d : ℕ} (r : OrderSixtyFourMarkedRoot d) (c : Order128RootChart) : Prop :=
  r.words.Checked c ∧
    ∀ m, let s := r.move m
      (r.move s.target).target = s.target ∧
        (s.target = m ∨ r.words.Moves c m s.target s.forward s.inverse)

instance {d : ℕ} (r : OrderSixtyFourMarkedRoot d) (c : Order128RootChart) :
    Decidable (r.Checked c) := by
  unfold Checked
  infer_instance

/-- The retained code pairs of a family of roots. -/
def Retained {n d : ℕ} (rows : Fin n → OrderSixtyFourMarkedRoot d) :=
  {t : Fin n × Fin (2 ^ d) // ((rows t.1).move t.2).target = t.2}

instance {n d : ℕ} (rows : Fin n → OrderSixtyFourMarkedRoot d) : Fintype (Retained rows) :=
  inferInstanceAs (Fintype {t : Fin n × Fin (2 ^ d) // ((rows t.1).move t.2).target = t.2})

/-- The factor set encoded by the root chart. -/
abbrev chartFactor (c : Order128RootChart) :=
  order64DecodedCocycle c.parentIndex c.parentRoot

/-- The retained pairs that admit a group model and a character with the given values. -/
def MarkedIndex {n d : ℕ} (rep : Fin n → Order128RootChart)
    (rows : Fin n → OrderSixtyFourMarkedRoot d) :=
  {t : Retained rows // ∃ h : IsCentralTwoCocycle (chartFactor (rep t.val.1)),
    ∃ φ : centralTwoModel (chartFactor (rep t.val.1)) h →* CentralTwo,
      ∀ x, (φ x).toAdd =
        (rows t.val.1).words.value t.val.2 (OrderSixtyFourMarkWords.label h x)}

instance {n d : ℕ} (rep : Fin n → Order128RootChart)
    (rows : Fin n → OrderSixtyFourMarkedRoot d) : Finite (MarkedIndex rep rows) :=
  Finite.of_injective
    (fun i : MarkedIndex rep rows => (i.val : Retained rows)) Subtype.val_injective

/-- An actual group realizing the retained pair. -/
noncomputable def markedModel {n d : ℕ} {rep : Fin n → Order128RootChart}
    {rows : Fin n → OrderSixtyFourMarkedRoot d} (i : MarkedIndex rep rows) : FiniteGrp.{0} :=
  centralTwoModel (chartFactor (rep i.val.val.1)) i.property.choose

/-- The character realizing the retained mark. -/
noncomputable def markedCharacter {n d : ℕ} {rep : Fin n → Order128RootChart}
    {rows : Fin n → OrderSixtyFourMarkedRoot d} (i : MarkedIndex rep rows) :
    markedModel i →* CentralTwo :=
  i.property.choose_spec.choose

/-- The number of realized marked pairs is at most the number of retained codes. -/
theorem markedIndex_card_le {n d : ℕ} (rep : Fin n → Order128RootChart)
    (rows : Fin n → OrderSixtyFourMarkedRoot d) :
    Nat.card (MarkedIndex rep rows) ≤ Nat.card (Retained rows) :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private theorem representative_cover {n d : ℕ} (hd : d ≤ 4)
    (rep : Fin n → Order128RootChart) (maps : Array (Fin 1060 × Fin n × ℕ))
    (inverse : Array ℕ) (hsource : Order128MappedRootSourceCover d maps)
    (hmap : Order128RootMapsChecked rep maps inverse)
    {G : Type} [Group G] [Finite G] (hG : Nat.card G = 64) (hr : Group.rank G = d) :
    ∃ j : Fin n, ∃ h : IsCentralTwoCocycle (chartFactor (rep j)),
      Nonempty (G ≃* centralTwoModel _ h) := by
  obtain ⟨i, k, hi, hk, hf, ⟨e⟩⟩ := order_sixty_four_nonsplit_root_model hG (hr.trans_le hd)
  obtain ⟨r, hparent, hroot⟩ := hsource i k (hi.trans hr) hk
  subst i
  subst k
  let row := maps[r.val]
  let source := order128Certificate row.1
  obtain ⟨hrep, ⟨f⟩⟩ : ∃ hrep : IsCentralTwoCocycle (chartFactor (rep row.2.1)),
      Nonempty (centralTwoModel (chartFactor source) hf ≃*
        centralTwoModel (chartFactor (rep row.2.1)) hrep) := by
    rcases hmap r with h | h
    · change source = rep row.2.1 at h
      rw [← h]
      exact ⟨hf, ⟨MulEquiv.refl _⟩⟩
    · exact Order128RootChart.root_iso_of_check source (rep row.2.1) row.2.2 inverse[r.val]! h hf
  exact ⟨row.2.1, hrep, ⟨e.symm.trans f⟩⟩

/-- Checked roots and character moves cover every marked group of the given rank. -/
theorem marked_cover {n d : ℕ} (hd : d ≤ 4)
    (rep : Fin n → Order128RootChart) (maps : Array (Fin 1060 × Fin n × ℕ))
    (inverse : Array ℕ) (hsource : Order128MappedRootSourceCover d maps)
    (hmap : Order128RootMapsChecked rep maps inverse)
    (rows : Fin n → OrderSixtyFourMarkedRoot d) (hrows : ∀ j, (rows j).Checked (rep j))
    {G : Type} [Group G] [Finite G] (hG : Nat.card G = 64) (hr : Group.rank G = d)
    (χ : G →* CentralTwo) :
    ∃ i : MarkedIndex rep rows, ∃ e : G ≃* markedModel i,
      ∀ x, markedCharacter i (e x) = χ x := by
  obtain ⟨j, hc, ⟨f⟩⟩ := representative_cover hd rep maps inverse hsource hmap hG hr
  let r := rows j
  let χ' := χ.comp f.symm.toMonoidHom
  obtain ⟨m, hm⟩ := OrderSixtyFourMarkWords.exists_code (hrows j).1 hd hc χ'
  let t := (r.move m).target
  obtain ⟨ht, hmove⟩ := (hrows j).2 m
  obtain ⟨u, hu⟩ : ∃ u : centralTwoModel (chartFactor (rep j)) hc ≃*
      centralTwoModel (chartFactor (rep j)) hc,
      ∀ x, r.words.value t (OrderSixtyFourMarkWords.label hc (u x)) = (χ' x).toAdd := by
    rcases hmove with h | h
    · have ht' : t = m := h
      exact ⟨MulEquiv.refl _, fun x => by rw [ht']; exact (hm x).symm⟩
    · obtain ⟨u, hu⟩ := OrderSixtyFourMarkWords.exists_move (hrows j).1 hc h
      exact ⟨u, fun x => (hu x).trans (hm x).symm⟩
  let b : Retained rows := ⟨(j, t), ht⟩
  let ψ := χ'.comp u.symm.toMonoidHom
  have hψ (x : centralTwoModel (chartFactor (rep j)) hc) :
      (ψ x).toAdd = r.words.value t (OrderSixtyFourMarkWords.label hc x) := by
    simpa only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      using (hu (u.symm x)).symm
  let i : MarkedIndex rep rows := ⟨b, hc, ψ, hψ⟩
  have e (x : G) : markedCharacter i ((f.trans u) x) = χ x := by
    apply Multiplicative.toAdd.injective
    have hmark := i.property.choose_spec.choose_spec (u (f x))
    change (markedCharacter i ((f.trans u) x)).toAdd =
      r.words.value t (OrderSixtyFourMarkWords.label hc (u (f x))) at hmark
    have hh : (χ' (f x)).toAdd = (χ x).toAdd := by
      simp only [χ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact hmark.trans ((hu (f x)).trans hh)
  exact ⟨i, f.trans u, e⟩

end OrderSixtyFourMarkedRoot
end Erdos1160

/-- info: 'Erdos1160.OrderSixtyFourMarkedRoot.marked_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.OrderSixtyFourMarkedRoot.marked_cover

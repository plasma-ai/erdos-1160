module

public import Erdos1160.RankFiveThirtyTwoLineChart
import all Erdos1160.CommonFixedFrattiniChart
import Erdos1160.RankFiveMixedThirtyTwoAction

/-!
# Counting common-line charts by unordered triples of lift indices
-/

@[expose] public section

open GroupExtension

namespace Erdos1160

private abbrev K := RankFiveThirtyTwoLineKernel
private abbrev Q := RankFiveThirtyTwoLineQuotient
private abbrev F := ZMod 2

private def sense (r i : Fin 5) (a : K) : F :=
  if h : i.val < r.val then a.toAdd (rankFiveThirtyTwoLineCoordinate r i h) else 0

private theorem sense_formula (r i : Fin 5) (a : K) :
    (rankFiveThirtyTwoLineAction r i a).toAdd 0 = a.toAdd 0 + sense r i a := by
  by_cases h : i.val < r.val
  · simp [rankFiveThirtyTwoLineAction_toAdd r i h, sense, h]
  · simp [rankFiveThirtyTwoLineAction_passive r i h, sense, h]

private abbrev Pair := {p : Fin 5 × Fin 5 // p.1 ≤ p.2}
private def keep (r : Fin 5) (p : Pair) (c : Fin 5) : Prop :=
  c = 0 ∨ r.val < c.val ∨ p.val.1.val + 1 < c.val
private instance (r : Fin 5) (p : Pair) (c : Fin 5) : Decidable (keep r p c) := by
  unfold keep; infer_instance

private abbrev Site (r : Fin 5) := {s : Pair × Fin 5 // keep r s.1 s.2}

private theorem square_exists {E : Type*} [Group E] (S : GroupExtension K E Q) (x : E) :
    ∃ a : K, x ^ 2 = S.inl a := by
  have h : x ^ 2 ∈ S.rightHom.ker := MonoidHom.mem_ker.mpr
    ((map_pow _ _ _).trans (rankFiveMixedBinaryQuotient_square (S.rightHom x)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ h)
  exact ⟨a, ha.symm⟩

private theorem kernel_inv (a : K) : a⁻¹ = a := by
  apply Multiplicative.toAdd.injective
  funext j
  exact CharTwo.neg_eq _

private theorem sense_square {E : Type*} [Group E] (r i j : Fin 5) (S : GroupExtension K E Q)
    (x y : E) (a b : K) (hx : S.conjAct x = rankFiveThirtyTwoLineAction r i)
    (hy : S.conjAct y = rankFiveThirtyTwoLineAction r j)
    (ha : x ^ 2 = S.inl a) (hb : y * x = S.inl b * (x * y)) :
    sense r j a = sense r i b := by
  have h := congrArg (fun z : K => z.toAdd 0) (frattini_extension_swap_norm S x y a b ha hb)
  rw [hx,hy] at h
  change (rankFiveThirtyTwoLineAction r j a).toAdd 0 =
    b.toAdd 0 + (rankFiveThirtyTwoLineAction r i b).toAdd 0 + a.toAdd 0 at h
  rw [sense_formula,sense_formula] at h
  exact (by decide +kernel : ∀ a b u v : F, a+u = b+(b+v)+a → u=v) _ _ _ _ h

private theorem sense_triple {E : Type*} [Group E] (r i j k : Fin 5) (S : GroupExtension K E Q)
    (x y z : E) (u v b : K) (hx : S.conjAct x = rankFiveThirtyTwoLineAction r i)
    (hy : S.conjAct y = rankFiveThirtyTwoLineAction r j) (hz : S.conjAct z = rankFiveThirtyTwoLineAction r k)
    (hu : y * x = S.inl u * (x * y)) (hv : z * x = S.inl v * (x * z))
    (hb : z * y = S.inl b * (y * z)) :
    sense r i b = sense r k u + sense r j v := by
  have h := congrArg (fun a : K => a.toAdd 0) (pivot_swap_deviation S x y z u v b hu hv hb)
  rw [hx,hy,hz] at h
  change b.toAdd 0 - (rankFiveThirtyTwoLineAction r i b).toAdd 0 =
    (v.toAdd 0 + (rankFiveThirtyTwoLineAction r k u).toAdd 0) -
    (u.toAdd 0 + (rankFiveThirtyTwoLineAction r j v).toAdd 0) at h
  rw [sense_formula,sense_formula,sense_formula] at h
  exact (by decide +kernel : ∀ a b c p q s : F,
    a-(a+p)=(b+(c+q))-(c+(b+s)) → p=q+s) _ _ _ _ _ _ h

private def coeff (a : Fin 5 → K) (b : Fin 5 → Fin 5 → K) (p : Pair) : K :=
  if p.val.1 = p.val.2 then a p.val.1 else b p.val.1 p.val.2

/-- The nonredundant coefficients in a canonical common-line action. -/
private theorem gWith_rankFiveThirtyTwoLineChart_le (r : Fin 5) (n : ℕ) :
    gWith (RankFiveThirtyTwoLineActionChart r) n ≤ 2 ^ Nat.card (Site r) := by
  classical
  let C := classesWith (RankFiveThirtyTwoLineActionChart r) n
  let : Finite C := (classesWith_finite _ _).to_subtype
  have hrep (c : C) : ∃ P : FiniteGrp.{0}, RankFiveThirtyTwoLineActionChart r P ∧ cls P = c.val := by
    obtain ⟨P,⟨_,h⟩,he⟩ := c.property
    exact ⟨P,h,he⟩
  choose P hp hcls using hrep
  choose S x hbij act using hp
  choose a ha using fun c j => square_exists (S c) (x c j)
  choose b hb using fun c i j => chart_swap (S c) (x c i) (x c j)
  let v (c : C) := coeff (a c) (b c)
  let code (c : C) (s : Site r) : F := (v c s.val.1).toAdd s.val.2
  have h₀ (c : C) (i : Fin 5) : sense r i (a c i) = 0 := by
    have h := congrArg (fun z : K => z.toAdd 0) (fixed_square_of_active_lift (S c) (x c i) _ (ha c i))
    rw [act] at h
    change (rankFiveThirtyTwoLineAction r i (a c i)).toAdd 0 = _ at h
    rw [sense_formula] at h
    exact (by decide +kernel : ∀ a b : F, a+b=a → b=0) _ _ h
  have h₁ (c : C) (i j : Fin 5) : sense r j (a c i) = sense r i (b c i j) :=
    sense_square r i j (S c) _ _ _ _ (act c i) (act c j) (ha c i) (hb c i j)
  have h₂ (c : C) (i j : Fin 5) : sense r i (a c j) = sense r j (b c i j) := by
    apply sense_square r j i (S c) (x c j) (x c i) _ _ (act c j) (act c i) (ha c j)
    calc
      _ = (S c).inl ((b c i j)⁻¹) * (x c j * x c i) := by rw [hb c i j,map_inv,inv_mul_cancel_left]
      _ = _ := by rw [kernel_inv]
  have h₃ (c : C) (i j k : Fin 5) : sense r i (b c j k) = sense r k (b c i j) + sense r j (b c i k) :=
    sense_triple r i j k (S c) _ _ _ _ _ _ (act c i) (act c j) (act c k) (hb c i j) (hb c i k) (hb c j k)
  have hinj : Function.Injective code := by
    intro c d he
    have hp (p : Pair) (l : Fin 5) (hl : keep r p l) : (v c p).toAdd l = (v d p).toAdd l :=
      congrFun he ⟨(p,l),hl⟩
    have hs (p : Pair) (l : Fin 5) (hl : p.val.1 < l) : sense r l (v c p) = sense r l (v d p) := by
      by_cases h : l.val < r.val
      · simp only [sense, dite_eq_left h]
        exact hp p _ (Or.inr (Or.inr (by change p.val.1.val+1 < l.val+1; omega)))
      · simp [sense,h]
    have hra (i j : Fin 5) (h : i < j) : sense r j (a c i) = sense r j (a d i) := by
      simpa [v,coeff] using hs ⟨(i,i),le_rfl⟩ j h
    have hrb (i j k : Fin 5) (h : i < j) (h' : i < k) : sense r k (b c i j) = sense r k (b d i j) := by
      simpa [v,coeff,h.ne] using hs ⟨(i,j),h.le⟩ k h'
    have hall (p : Pair) : v c p = v d p := by
      apply Multiplicative.toAdd.injective
      funext l
      by_cases hl : keep r p l
      · exact hp p l hl
      have hn : l.val ≠ 0 ∧ l.val ≤ r.val ∧ l.val ≤ p.val.1.val+1 := by
        unfold keep at hl
        have h : l ≠ 0 := fun h => hl (Or.inl h)
        exact ⟨fun hz => h (Fin.ext hz), by omega, by omega⟩
      let i : Fin 5 := ⟨l.val-1,by omega⟩
      have hi : i.val < r.val := by dsimp [i]; omega
      have hc : rankFiveThirtyTwoLineCoordinate r i hi = l := Fin.ext (by change l.val-1+1=l.val; omega)
      suffices sense r i (v c p) = sense r i (v d p) by simpa [sense,hi,hc] using this
      have aux (i j k : Fin 5) (hij : i ≤ j) (hjk : j ≤ k) :
          sense r i (if j = k then a c j else b c j k) =
            sense r i (if j = k then a d j else b d j k) := by
        by_cases hj : j = k
        · subst k
          simp only
          by_cases he : i = j
          · subst j
            exact (h₀ c i).trans (h₀ d i).symm
          · have h := lt_of_le_of_ne hij he
            exact (h₂ c i j).trans ((hrb i j j h h).trans (h₂ d i j).symm)
        · simp only [ite_eq_right hj]
          by_cases he : i = j
          · subst j
            exact (h₁ c i k).symm.trans ((hra i k (lt_of_le_of_ne hjk hj)).trans (h₁ d i k))
          · have hij' := lt_of_le_of_ne hij he
            have hik := lt_of_lt_of_le hij' hjk
            exact (h₃ c i j k).trans ((congrArg₂ (· + ·) (hrb i j k hij' hik) (hrb i k j hik hij')).trans
              (h₃ d i j k).symm)
      exact aux i p.val.1 p.val.2 (show l.val-1 ≤ p.val.1.val by omega) p.property
    have hi := mulEquiv_of_same_elementary_lifts (S c) (S d) (x c) (x d)
      (fun i => (act c i).trans (act d i).symm)
      (fun i => ⟨a c i,ha c i, by
        have h : a c i = a d i := by simpa [v,coeff] using hall ⟨(i,i),le_rfl⟩
        rw [h,ha]⟩)
      (fun i j hij => ⟨b c i j,hb c i j,by
        have h : b c i j = b d i j := by simpa [v,coeff,hij.ne] using hall ⟨(i,j),hij.le⟩
        rw [h,hb]⟩) (hbij c) (hbij d)
    exact Subtype.ext ((hcls c).symm.trans (((cls_eq_iff _ _).2 hi).trans (hcls d)))
  calc
    _ ≤ Nat.card (Site r → F) := (Nat.card_coe_set_eq C).symm.trans_le (Nat.card_le_card_of_injective code hinj)
    _ = _ := by rw [Nat.card_fun,Nat.card_zmod]

/-- The three common-line charts cost fifty, forty-four, and forty-one bits respectively. -/
theorem gWith_rankFiveThirtyTwoLineActionChart_le (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4) (n : ℕ) :
    gWith (RankFiveThirtyTwoLineActionChart r) n ≤ 2 ^ (if r = 2 then 50 else if r = 3 then 44 else 41) := by
  refine (gWith_rankFiveThirtyTwoLineChart_le r n).trans_eq ?_
  congr 1
  rw [Nat.card_eq_fintype_card]
  rcases hr with rfl | rfl | rfl <;> decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_rankFiveThirtyTwoLineActionChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rankFiveThirtyTwoLineActionChart_le

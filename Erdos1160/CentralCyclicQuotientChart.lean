module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Charts for central cyclic extensions

Powers of a lifted quotient generator and of the kernel generator give
the chart. Multiplication uses the order of the kernel generator and one
power parameter for the quotient generator.
-/

@[expose] public section

namespace Erdos1160

/-- A word in a lifted quotient generator and a kernel generator. -/
def cyclicQuotientWord {G : Type*} [Group G] {m n : ℕ} (x z : G)
    (u : Fin m × Fin n) : G :=
  x ^ (u.1 : ℕ) * z ^ (u.2 : ℕ)

private def cyclicQuotientProduct {m n : ℕ} (a : Fin n)
    (u v : Fin m × Fin n) : Fin m × Fin n :=
  let i := (u.1 : ℕ) + v.1
  let j := (a : ℕ) * (i / m) + ((u.2 : ℕ) + v.2)
  ⟨⟨i % m, Nat.mod_lt _ (Nat.zero_lt_of_lt u.1.isLt)⟩,
    ⟨j % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩⟩

private theorem cyclic_quotient_word_mul {G : Type*} [Group G] {m n : ℕ} (a : Fin n)
    (x z : G) (hcomm : Commute z x) (hz : z ^ n = 1) (hx : x ^ m = z ^ (a : ℕ))
    (u v : Fin m × Fin n) :
    cyclicQuotientWord x z u * cyclicQuotientWord x z v =
      cyclicQuotientWord x z (cyclicQuotientProduct a u v) := by
  let i := (u.1 : ℕ) + v.1
  let j := (u.2 : ℕ) + v.2
  let k := (a : ℕ) * (i / m) + j
  have hxred : x ^ i = x ^ (i % m) * z ^ ((a : ℕ) * (i / m)) := by
    calc
      x ^ i = x ^ (i % m + m * (i / m)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, hx, pow_mul]
  have hzred : z ^ (k % n) = z ^ k := by
    calc
      z ^ (k % n) = z ^ (k % n + n * (k / n)) := by
        rw [pow_add, pow_mul, hz, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  calc
    _ = x ^ i * z ^ j := by
      unfold cyclicQuotientWord
      rw [(hcomm.pow_pow _ _).mul_mul_mul_comm, ← pow_add, ← pow_add]
    _ = x ^ (i % m) * z ^ k := by
      rw [hxred]
      simp only [k, pow_add, mul_assoc]
    _ = _ := by rw [← hzred]; rfl

/-- Equal power parameters on bijective charts give isomorphic groups. -/
theorem cyclic_quotient_mulEquiv_of_chart {G H : Type*} [Group G] [Group H]
    {m n : ℕ} (a : Fin n) (x z : G) (x' z' : H)
    (hcomm : Commute z x) (hz : z ^ n = 1) (hx : x ^ m = z ^ (a : ℕ))
    (hbij : Function.Bijective (cyclicQuotientWord (m := m) (n := n) x z))
    (hcomm' : Commute z' x') (hz' : z' ^ n = 1) (hx' : x' ^ m = z' ^ (a : ℕ))
    (hbij' : Function.Bijective (cyclicQuotientWord (m := m) (n := n) x' z')) :
    Nonempty (G ≃* H) := by
  let e := Equiv.ofBijective _ hbij
  let e' := Equiv.ofBijective _ hbij'
  let f := e.symm.trans e'
  have hf (u : Fin m × Fin n) : f (cyclicQuotientWord x z u) =
      cyclicQuotientWord x' z' u := by
    change e' (e.symm (e u)) = e' u
    rw [e.symm_apply_apply]
  refine ⟨{ f with map_mul' := ?_ }⟩
  intro g h
  obtain ⟨u, rfl⟩ := hbij.2 g
  obtain ⟨v, rfl⟩ := hbij.2 h
  change f (cyclicQuotientWord x z u * cyclicQuotientWord x z v) =
    f (cyclicQuotientWord x z u) * f (cyclicQuotientWord x z v)
  rw [cyclic_quotient_word_mul a x z hcomm hz hx, hf, hf, hf,
    cyclic_quotient_word_mul a x' z' hcomm' hz' hx']

private theorem exists_fin_pow_eq_of_mem_zpowers {G : Type*} [Group G] [Finite G]
    {x z : G} {n : ℕ} (hx : orderOf x = n) (hz : z ∈ Subgroup.zpowers x) :
    ∃ i : Fin n, x ^ (i : ℕ) = z := by
  classical
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp
    ((isOfFinOrder_of_finite x).mem_zpowers_iff_mem_range_orderOf.mp hz)
  exact ⟨⟨i, by simpa only [Finset.mem_range, hx] using hi⟩, heq⟩

/-- A marked cyclic-kernel, cyclic-quotient map determines bijective word coordinates. -/
theorem cyclic_quotient_chart_of_order {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (f : G →* H) {x z : G} {m n : ℕ} (hx : orderOf (f x) = m) (hz : orderOf z = n)
    (hgen : Subgroup.zpowers (f x) = ⊤) (hker : f.ker = Subgroup.zpowers z) :
    ∃ a : Fin n, x ^ m = z ^ (a : ℕ) ∧
      Function.Bijective (cyclicQuotientWord (m := m) (n := n) x z) := by
  have hzf : f z = 1 := MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_zpowers z)
  have hxm : x ^ m ∈ Subgroup.zpowers z := by
    rw [← hker, MonoidHom.mem_ker, map_pow, ← hx, pow_orderOf_eq_one]
  obtain ⟨a, ha⟩ := exists_fin_pow_eq_of_mem_zpowers hz hxm
  refine ⟨a, ha.symm, ?_, ?_⟩
  · intro u v huv
    have hmap (t : Fin m × Fin n) :
        f (cyclicQuotientWord x z t) = (f x) ^ (t.1 : ℕ) := by
      simp only [cyclicQuotientWord, map_mul, map_pow, hzf, one_pow, mul_one]
    have hfirst : u.1 = v.1 := Fin.ext (pow_injOn_Iio_orderOf
      (show (u.1 : ℕ) < orderOf (f x) by rw [hx]; exact u.1.isLt)
      (show (v.1 : ℕ) < orderOf (f x) by rw [hx]; exact v.1.isLt)
      ((hmap u).symm.trans ((congrArg f huv).trans (hmap v))))
    have hsecond : u.2 = v.2 := by
      apply Fin.ext
      apply pow_injOn_Iio_orderOf (x := z)
      · simpa only [hz, Set.mem_Iio] using u.2.isLt
      · simpa only [hz, Set.mem_Iio] using v.2.isLt
      unfold cyclicQuotientWord at huv
      rw [hfirst] at huv
      exact mul_left_cancel huv
    exact Prod.ext hfirst hsecond
  · intro g
    have hfg : f g ∈ Subgroup.zpowers (f x) := by rw [hgen]; exact Subgroup.mem_top _
    obtain ⟨i, hi⟩ := exists_fin_pow_eq_of_mem_zpowers hx hfg
    have hresidual : (x ^ (i : ℕ))⁻¹ * g ∈ Subgroup.zpowers z := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_pow, hi, inv_mul_cancel]
    obtain ⟨j, hj⟩ := exists_fin_pow_eq_of_mem_zpowers hz hresidual
    exact ⟨(i, j), by simp [cyclicQuotientWord, hj]⟩

/-- A group with a central cyclic kernel and cyclic quotient admits a chart of their orders. -/
theorem central_cyclic_quotient_chart_exists {G : Type*} [Group G] [Finite G]
    {m n : ℕ} (K : Subgroup G) [K.Normal] [IsCyclic K] [IsCyclic (G ⧸ K)]
    (hcentral : K ≤ Subgroup.center G) (hK : Nat.card K = n) (hQ : Nat.card (G ⧸ K) = m) :
    ∃ (a : Fin n) (x z : G), Commute z x ∧ z ^ n = 1 ∧ x ^ m = z ^ (a : ℕ) ∧
      Function.Bijective (cyclicQuotientWord (m := m) (n := n) x z) := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := K)
  have hzorder : orderOf (z : G) = n :=
    (Subgroup.orderOf_coe z).trans ((orderOf_eq_card_of_forall_mem_zpowers hz).trans hK)
  have hzK : Subgroup.zpowers (z : G) = K :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property) (by
      rw [Nat.card_zpowers, hzorder, hK])
  obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := G ⧸ K)
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective K y
  let f := QuotientGroup.mk' K
  have hxorder : orderOf (f x) = m := hx ▸ (orderOf_eq_card_of_forall_mem_zpowers hy).trans hQ
  have hgen : Subgroup.zpowers (f x) = ⊤ := hx ▸ eq_top_iff.mpr (fun g _ => hy g)
  have hker : f.ker = Subgroup.zpowers (z : G) := (QuotientGroup.ker_mk' K).trans hzK.symm
  obtain ⟨a, ha, hbij⟩ := cyclic_quotient_chart_of_order f hxorder hzorder hgen hker
  exact ⟨a, x, z, (Subgroup.mem_center_iff.mp (hcentral z.property) x).symm,
    hzorder ▸ pow_orderOf_eq_one _, ha, hbij⟩

/-- The group admits a cyclic extension chart with a central kernel of the stated sizes. -/
def HasCyclicQuotientChart (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (a : Fin n) (x z : G), Commute z x ∧ z ^ n = 1 ∧ x ^ m = z ^ (a : ℕ) ∧
    Function.Bijective (cyclicQuotientWord (m := m) (n := n) x z)

/-- There is at most one group class per power parameter in the cyclic extension charts. -/
theorem gWith_cyclic_quotient_chart_le (m n : ℕ) :
    gWith (HasCyclicQuotientChart m n) (m * n) ≤ n := by
  classical
  let chart (a : Fin n) (G : FiniteGrp.{0}) : Prop :=
    ∃ x z : G, Commute z x ∧ z ^ n = 1 ∧ x ^ m = z ^ (a : ℕ) ∧
      Function.Bijective (cyclicQuotientWord (m := m) (n := n) x z)
  let representative (a : Fin n) :=
    if h : ∃ G : FiniteGrp.{0}, chart a G then cls (Classical.choose h)
    else cls (FiniteGrp.of PUnit)
  have hsub : classesWith (HasCyclicQuotientChart m n) (m * n) ⊆
      ((Finset.univ.image representative : Finset _) : Set _) := by
    rintro _ ⟨G, ⟨_, a, hG⟩, rfl⟩
    have h : ∃ H : FiniteGrp.{0}, chart a H := ⟨G, hG⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine ⟨a, ?_⟩
    dsimp only [representative]
    rw [dite_eq_left h, cls_eq_iff]
    obtain ⟨x, z, hcomm, hz, hx, hbij⟩ := Classical.choose_spec h
    obtain ⟨x', z', hcomm', hz', hx', hbij'⟩ := hG
    exact cyclic_quotient_mulEquiv_of_chart a x z x' z' hcomm hz hx hbij hcomm' hz' hx' hbij'
  calc
    _ ≤ ((Finset.univ.image representative : Finset _) : Set _).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.image representative).card := Set.ncard_coe_finset _
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

end Erdos1160

/-- info: 'Erdos1160.central_cyclic_quotient_chart_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.central_cyclic_quotient_chart_exists

/-- info: 'Erdos1160.gWith_cyclic_quotient_chart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_cyclic_quotient_chart_le

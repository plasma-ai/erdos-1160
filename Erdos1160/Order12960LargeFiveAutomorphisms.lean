module

public import Erdos1160.Order12960LargeFiveGenerators
import Erdos1160.NormalAbelianHallCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SylowCore

@[expose] public section

open Subgroup Finset

namespace Erdos1160

private abbrev largeFiveMark (G : Type) [Group G] :=
  Σ P : Sylow 5 G, {x : P // x ≠ 1} × {b : normalizer (P : Set G) // b.val ∉ P}

private theorem largeFiveMark_card {G : Type} [Group G] [Finite G]
    (hP : ∀ P : Sylow 5 G, Nat.card P = 5)
    (hM : ∀ P : Sylow 5 G, Nat.card (normalizer (P : Set G)) = 10)
    (h5 : Nat.card (Sylow 5 G) = 1296) : Nat.card (largeFiveMark G) = 1296 * 20 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Sylow 5 G) := Fintype.ofFinite _
  have hX (P : Sylow 5 G) : Nat.card {x : P // x ≠ 1} = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) (hP P)
  have hY (P : Sylow 5 G) : Nat.card {b : normalizer (P : Set G) // b.val ∉ P} = 5 := by
    let N := normalizer (P : Set G)
    have hpos : Nat.card {b : N // b.val ∈ P} = 5 :=
      (Nat.card_congr (subgroupOfEquivOfLe P.le_normalizer).toEquiv).trans (hP P)
    change Nat.card {b : N // ¬ b.val ∈ P} = 5
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    rw [hpos, show Nat.card N = 10 from hM P]
  unfold largeFiveMark
  rw [Nat.card_sigma]
  simp only [Nat.card_prod, hX, hY, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, h5]
  decide

/-- In the branch with 1296 Sylow five subgroups, the normalizer and two ternary marks bound the automorphisms. -/
theorem card_mulAut_simple_12960_le_of_1296_sylow_five (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 12960) (_hn : ¬ Group.IsSolvable G)
    (h5 : Nat.card (Sylow 5 G) = 1296) : Nat.card (MulAut G) ≤ 4353564672000 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hP (P : Sylow 5 G) : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2592) hG (by decide)).1
  have hM (P : Sylow 5 G) : Nat.card (normalizer (P : Set G)) = 10 := by
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, h5, hG] at h
    omega
  have hA (A : Sylow 3 G) : Nat.card A = 81 :=
    (sylow_card_index_of_card_eq_prime_pow_mul A (a := 4) (k := 160) hG (by decide)).1
  let P : Sylow 5 G := default
  let A : Sylow 3 G := default
  let M := normalizer (P : Set G)
  obtain ⟨D,u,y,hD,hDA,huD,hcent,huy,hgen⟩ := Order12960.large_five_generators hG P (hM P) A (hA A)
  obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card' (G := P) 5 (by rw [hP])
  let x : G := w
  have hx : orderOf x = 5 := (orderOf_injective P.toSubgroup.subtype P.toSubgroup.subtype_injective w).trans hw
  have hxne : x ≠ 1 := by intro he; rw [he,orderOf_one] at hx; omega
  have hxP : zpowers x = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr w.property)
    (by rw [Nat.card_zpowers, hx, hP])
  have hnle : ¬ M ≤ P.toSubgroup := fun h => by
    have hh := Subgroup.card_le_of_le h
    rw [show Nat.card M = 10 from hM P, show Nat.card P.toSubgroup = 5 from hP P] at hh
    omega
  obtain ⟨b,hb,hbP⟩ := IsConcreteLE.not_le_iff_exists.mp hnle
  have hMgen : zpowers x ⊔ zpowers b = M := by
    rw [hxP]
    let L := P.toSubgroup ⊔ zpowers b
    have hLM : L ≤ M := sup_le P.le_normalizer (zpowers_le.mpr hb)
    have hstrict : P.toSubgroup < L := lt_of_le_of_ne le_sup_left fun he =>
      hbP (he.symm ▸ ((show zpowers b ≤ L from le_sup_right) (mem_zpowers b)))
    have hgt := Subgroup.card_lt_of_lt hstrict
    have hdiv := Subgroup.card_dvd_of_le hLM
    have hpdiv := Subgroup.card_dvd_of_le hstrict.le
    rw [show Nat.card M = 10 from hM P] at hdiv
    rw [show Nat.card P.toSubgroup = 5 from hP P] at hgt hpdiv
    have hlo : 10 ≤ Nat.card L := by omega
    exact eq_of_le_of_card_ge hLM ((hM P).trans_le hlo)
  let V (e : MulAut G) := P.mapSurjective (f := e.toMonoidHom) e.surjective
  let T (e : MulAut G) := A.mapSurjective (f := e.toMonoidHom) e.surjective
  let five (e : MulAut G) : largeFiveMark G := by
    have hNM : M.map e.toMonoidHom = normalizer ((V e) : Set G) :=
      Subgroup.map_normalizer_eq_of_bijective (f := e.toMonoidHom) P.toSubgroup e.bijective
    have hxb : e x ∈ (V e).toSubgroup := ⟨x,w.property,rfl⟩
    have hbb : e b ∈ normalizer ((V e) : Set G) := hNM ▸ (Subgroup.mem_map_of_mem _ hb)
    refine ⟨V e, ⟨⟨e x,hxb⟩, ?_⟩, ⟨⟨e b,hbb⟩, ?_⟩⟩
    · intro he
      exact hxne (e.injective ((congrArg (fun z : V e => z.val) he).trans e.map_one.symm))
    · rintro ⟨v,hv,he⟩
      exact hbP (e.injective he ▸ hv)
  let Three := Σ A : Sylow 3 G, D →* A
  let three (e : MulAut G) : Three :=
    ⟨T e, (e.toMonoidHom.comp D.subtype).codRestrict (T e).toSubgroup
      (fun v => ⟨v.val,hDA v.property,rfl⟩)⟩
  let rep (z : G) : MulAut G := if h : ∃ e : MulAut G, e u = z then h.choose else 1
  have hrep (e : MulAut G) : rep (e u) u = e u := by
    have h : ∃ f : MulAut G, f u = e u := ⟨e,rfl⟩
    simp only [rep,dite_eq_left h]
    exact h.choose_spec
  let finalMark (e : MulAut G) : conjugatesOf u := by
    refine ⟨(rep (e u)).symm (e y),?_⟩
    have hh := (rep (e u)).symm.toMonoidHom.map_isConj (e.toMonoidHom.map_isConj huy)
    change IsConj u _
    have hu : (rep (e u)).symm (e u) = u := (congrArg (rep (e u)).symm (hrep e).symm).trans
      ((rep (e u)).symm_apply_apply u)
    change IsConj ((rep (e u)).symm (e u)) ((rep (e u)).symm (e y)) at hh
    rwa [hu] at hh
  let encode (e : MulAut G) := (five e, three e, finalMark e)
  have hi : Function.Injective encode := by
    intro e f he
    have hx' : e x = f x := congrArg (fun z : largeFiveMark G × Three × conjugatesOf u => (z.1.2.1.val.val : G)) he
    have hb' : e b = f b := congrArg (fun z : largeFiveMark G × Three × conjugatesOf u => (z.1.2.2.val.val : G)) he
    have hd' (d : D) : e d = f d := congrArg (fun z : largeFiveMark G × Three × conjugatesOf u => ((z.2.1.2 d).val : G)) he
    have hu' := hd' ⟨u,huD⟩
    have hf' := congrArg (fun z : largeFiveMark G × Three × conjugatesOf u => z.2.2.val) he
    change (rep (e u)).symm (e y) = (rep (f u)).symm (f y) at hf'
    change e u = f u at hu'
    rw [hu'] at hf'
    have hy' := (rep (f u)).symm.injective hf'
    let E := e.toMonoidHom.eqLocus f.toMonoidHom
    have hM' : M ≤ E := hMgen ▸ sup_le (zpowers_le.mpr hx') (zpowers_le.mpr hb')
    have h : (M ⊔ D) ⊔ zpowers y ≤ E := sup_le (sup_le hM' (fun v hv => hd' ⟨v,hv⟩)) (zpowers_le.mpr hy')
    rw [show M ⊔ D ⊔ zpowers y = ⊤ from hgen] at h
    exact MulEquiv.ext (fun v => h (Subgroup.mem_top v))
  let : Fintype (Sylow 3 G) := Fintype.ofFinite _
  let (B : Sylow 3 G) : Finite (D →* B) := Finite.of_injective (fun f : D →* B => (f : D → B)) DFunLike.coe_injective
  have hidx : A.index = 160 := (sylow_card_index_of_card_eq_prime_pow_mul A
    (a := 4) (k := 160) hG (by decide)).2
  have h3 : Nat.card Three ≤ 160 * 81 ^ 2 := by
    change Nat.card (Σ B : Sylow 3 G, D →* B) ≤ _
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : Sylow 3 G, 81 ^ 2 := Finset.sum_le_sum fun B _ => card_monoidHom_le_pow_rank.trans
        (by rw [hA B]; exact Nat.pow_le_pow_right (by decide) (rank_le_of_card_prime_pow D Nat.prime_three (a := 2) hD))
      _ ≤ _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
        exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide) (hidx ▸ A.card_dvd_index))
  have hy : Nat.card (conjugatesOf u) ≤ 160 := by
    rw [Nat.card_coe_set_eq, ← Subgroup.index_centralizer_eq_ncard]
    exact Nat.le_of_dvd (by decide) (hidx ▸ Subgroup.index_dvd_of_le hcent)
  refine (Nat.card_le_card_of_injective encode hi).trans ?_
  rw [Nat.card_prod, Nat.card_prod, largeFiveMark_card hP hM h5]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 hy)

end Erdos1160

/-- info: 'Erdos1160.card_mulAut_simple_12960_le_of_1296_sylow_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_mulAut_simple_12960_le_of_1296_sylow_five

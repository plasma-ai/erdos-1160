module

public import Erdos1160.Order1512Sylow
import Erdos1160.PrimeCommutingOrbitFixedPoints
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The Sylow seven centralizer at order 1512

An element of order three centralizing a Sylow seven subgroup would fix
fifteen Sylow seven subgroups. Its cyclic subgroup has a normalizer acting
transitively on those fixed points, which forces a factor of five.
-/

@[expose] public section

open MulAction

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]

private theorem order1512_card_fixedBy_three_of_centralizes_seven
    (hG : Nat.card G = 1512) (h36 : Nat.card (Sylow 7 G) = 36)
    (hfaith : Function.Injective (MulAction.toPermHom G (Sylow 7 G))) (P : Sylow 7 G)
    {d : G} (hd : orderOf d = 3) (hdC : d ∈ Subgroup.centralizer (P : Set G)) :
    Nat.card (fixedBy (Sylow 7 G) d) = 15 := by
  let X := Sylow 7 G
  have hX : Nat.card X = 36 := h36
  have hpfix : fixedPoints (P : Subgroup G) X = {P} := by
    ext Q
    rw [Set.mem_singleton_iff]
    constructor
    · exact fun h => order1512_fixed_sylow_seven_eq hG P Q (mem_fixedPoints.mp h)
    · intro h
      subst Q
      exact mem_fixedPoints.mpr fun p => Sylow.smul_eq_iff_mem_normalizer.mpr (P.le_normalizer p.property)
  have hcomm (p : P) (Q : X) : d • (p • Q) = p • (d • Q) := by
    change d • ((p : G) • Q) = (p : G) • (d • Q)
    rw [← mul_smul, ← mul_smul, Subgroup.mem_centralizer_iff.mp hdC p p.property]
  have hm7 : Nat.card (fixedBy X d) ≡ 1 [MOD 7] :=
    card_fixedPoints_modEq_one_of_commutes (P := (P : Subgroup G))
      (order1512_sylow_seven_card hG P) (by simp [hpfix]) (d • ·) hcomm
  let D := Subgroup.zpowers d
  have hDFix : fixedPoints D X = fixedBy X d := by
    ext Q
    rw [mem_fixedPoints]
    constructor
    · exact fun h => h ⟨d, Subgroup.mem_zpowers d⟩
    · intro h u
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp u.property
      change (u : G) • Q = Q
      rw [← hk]
      exact mem_fixedBy.mp (mem_fixedBy_zpow h k)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpD : IsPGroup 3 D := IsPGroup.of_card (n := 1) (by
    change Nat.card (Subgroup.zpowers d) = 3 ^ 1
    rw [Nat.card_zpowers, hd, pow_one])
  have hm3 := hpD.card_modEq_card_fixedPoints X
  rw [hDFix, hX] at hm3
  have hnfix : ¬ ∀ Q : X, d • Q = Q := by
    intro hall
    have he : MulAction.toPermHom G X d = 1 := Equiv.ext hall
    have he' : d = 1 := hfaith (he.trans (map_one (MulAction.toPermHom G X)).symm)
    simp [he'] at hd
  have hproper : fixedBy X d ⊂ Set.univ := by
    apply Set.ssubset_univ_iff.mpr
    intro he
    exact hnfix fun Q => mem_fixedBy.mp (he.symm ▸ Set.mem_univ Q)
  have hlt : Nat.card (fixedBy X d) < 36 := by
    rw [← hX, Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard hproper
  change Nat.card (fixedBy X d) % 7 = 1 at hm7
  change 0 = Nat.card (fixedBy X d) % 3 at hm3
  have htest : ∀ k : Fin 36, k.val % 7 = 1 → k.val % 3 = 0 → k.val = 15 := by
    decide +kernel
  exact htest ⟨_, hlt⟩ hm7 hm3.symm

private theorem order1512_zpowers_eq_of_order_three_in_seven_normalizer
    (hG : Nat.card G = 1512) (h36 : Nat.card (Sylow 7 G) = 36) (P : Sylow 7 G)
    (d : Subgroup.centralizer (P : Set G)) (hd : orderOf d = 3)
    {y : G} (hy : y ∈ Subgroup.normalizer (P : Set G)) (hyo : orderOf y = 3) :
    Subgroup.zpowers y = Subgroup.zpowers (d : G) := by
  let C := Subgroup.centralizer (P : Set G)
  let N := Subgroup.normalizer (P : Set G)
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer _
  have hN : Nat.card N = 42 := order1512_seven_normalizer_card hG h36 P
  have hP : Nat.card P = 7 := order1512_sylow_seven_card hG P
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsMulCommutative P := inferInstance
  have hPC : (P : Subgroup G) ≤ C := Subgroup.le_centralizer _
  have h3 : 3 ∣ Nat.card C := hd ▸ orderOf_dvd_natCard d
  have h7 : 7 ∣ Nat.card C := hP ▸ Subgroup.card_dvd_of_le hPC
  have h42 : Nat.card C ∣ 42 := hN ▸ Subgroup.card_dvd_of_le hCN
  have hCcas : Nat.card C = 21 ∨ Nat.card C = 42 := by
    have htest : ∀ k : Fin 43, 3 ∣ k.val → 7 ∣ k.val → k.val ∣ 42 →
        k.val = 21 ∨ k.val = 42 := by decide +kernel
    exact htest ⟨Nat.card C, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h42)⟩ h3 h7 h42
  let M := C.subgroupOf N
  let : M.Normal := Subgroup.normal_subgroupOf_centralizer_normalizer (P : Set G)
  have hMC : Nat.card M = Nat.card C :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCN).toEquiv
  have hm3 : ¬ 3 ∣ Nat.card (N ⧸ M) := by
    change ¬ 3 ∣ M.index
    intro hi
    have hh := Nat.mul_dvd_mul (hMC.symm ▸ h3) hi
    rw [M.card_mul_index, hN] at hh
    exact (by decide : ¬ 3 * 3 ∣ 42) hh
  let π := QuotientGroup.mk' M
  let yN : N := ⟨y, hy⟩
  have hyN : orderOf yN = 3 := (Subgroup.orderOf_coe yN).symm.trans hyo
  have hyπ : orderOf (π yN) = 1 := by
    have hdiv : orderOf (π yN) ∣ 3 := hyN ▸ orderOf_map_dvd π yN
    rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with h | h
    · exact h
    · exact (hm3 (h ▸ orderOf_dvd_natCard (π yN))).elim
  have hyM : yN ∈ M := (QuotientGroup.eq_one_iff yN).mp (orderOf_eq_one_iff.mp hyπ)
  let yC : C := ⟨y, hyM⟩
  have hyCorder : orderOf yC = 3 := (Subgroup.orderOf_coe yC).symm.trans hyo
  have hfac : (Nat.card C).factorization 3 = 1 := by
    rcases hCcas with hC | hC <;> rw [hC] <;> decide +kernel
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S : Sylow 3 C := Sylow.ofCard (Subgroup.zpowers d) (by
    rw [Nat.card_zpowers, hd, hfac, pow_one])
  let T : Sylow 3 C := Sylow.ofCard (Subgroup.zpowers yC) (by
    rw [Nat.card_zpowers, hyCorder, hfac, pow_one])
  let W := Subgroup.normalizer (S : Set C)
  let E := (P : Subgroup G).subgroupOf C
  have hE : Nat.card E = 7 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv).trans hP
  have hEZ : E ≤ Subgroup.center C := by
    intro p hp
    apply Subgroup.mem_center_iff.mpr
    intro z
    exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp z.property p hp).symm)
  have hEW : E ≤ W := hEZ.trans
    ((Subgroup.center_le_centralizer _).trans (Subgroup.centralizer_le_normalizer _))
  have hS : Nat.card S = 3 := by rw [S.card_eq_multiplicity, hfac, pow_one]
  have h3W : 3 ∣ Nat.card W := hS ▸ Subgroup.card_dvd_of_le S.le_normalizer
  have h7W : 7 ∣ Nat.card W := hE ▸ Subgroup.card_dvd_of_le hEW
  have h21 : 21 ∣ Nat.card W :=
    (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3W h7W
  have hprod : Nat.card W * Nat.card (Sylow 3 C) = Nat.card C := by
    rw [S.card_eq_index_normalizer]
    exact W.card_mul_index
  have hbound := Nat.mul_le_mul_right (Nat.card (Sylow 3 C)) (Nat.le_of_dvd Nat.card_pos h21)
  rw [hprod] at hbound
  have hmod := card_sylow_modEq_one 3 C
  change Nat.card (Sylow 3 C) % 3 = 1 at hmod
  have hcount : Nat.card (Sylow 3 C) = 1 := by omega
  let : Subsingleton (Sylow 3 C) := Finite.card_le_one_iff_subsingleton.mp hcount.le
  have heq : Subgroup.zpowers yC = Subgroup.zpowers d :=
    congrArg (fun A : Sylow 3 C => (A : Subgroup C)) (Subsingleton.elim T S)
  have hmap := congrArg (Subgroup.map C.subtype) heq
  simp only [MonoidHom.map_zpowers, Subgroup.subtype_apply] at hmap
  exact hmap

/-- In a faithful degree-36 Sylow seven action at order 1512, the centralizer
of a Sylow seven subgroup has order prime to three. -/
theorem order1512_three_not_dvd_seven_centralizer
    (hG : Nat.card G = 1512) (h36 : Nat.card (Sylow 7 G) = 36)
    (hfaith : Function.Injective (MulAction.toPermHom G (Sylow 7 G))) (P : Sylow 7 G) :
    ¬ 3 ∣ Nat.card (Subgroup.centralizer (P : Set G)) := by
  intro hh
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨d, hd⟩ := exists_prime_orderOf_dvd_card' 3 hh
  let u := (d : G)
  have hu : orderOf u = 3 := (Subgroup.orderOf_coe d).trans hd
  have hfixed := order1512_card_fixedBy_three_of_centralizes_seven hG h36 hfaith P hu d.property
  let X := Sylow 7 G
  let D := Subgroup.zpowers u
  let W := Subgroup.normalizer (D : Set G)
  have hPfix : u • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr
    (Subgroup.centralizer_le_normalizer _ d.property)
  have ho : orbit W P = fixedBy X u := by
    ext Q
    constructor
    · rintro ⟨g, rfl⟩
      have hconj : (g : G)⁻¹ * u * (g : G) ∈ D := by
        have hginv : (g : G)⁻¹ ∈ W := W.inv_mem g.property
        simpa only [inv_inv] using
          (Subgroup.mem_normalizer_iff.mp hginv u).mp (Subgroup.mem_zpowers u)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
      have hfix : ((g : G)⁻¹ * u * (g : G)) • P = P := by
        rw [← hk]
        exact mem_fixedBy.mp (mem_fixedBy_zpow (mem_fixedBy.mpr hPfix) k)
      change u • ((g : G) • P) = (g : G) • P
      calc
        _ = (g : G) • (((g : G)⁻¹ * u * (g : G)) • P) := by
          simp only [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
        _ = _ := congrArg ((g : G) • ·) hfix
    · intro hQ
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
      let y := g⁻¹ * u * g
      have hy : y ∈ Subgroup.normalizer (P : Set G) := Sylow.smul_eq_iff_mem_normalizer.mp (by
        change (g⁻¹ * u * g) • P = P
        rw [mul_smul, mul_smul, hg, mem_fixedBy.mp hQ, ← hg, inv_smul_smul])
      have hyo : orderOf y = 3 := by
        simpa only [MulAut.conj_apply, inv_inv, u, y] using
          ((MulAut.conj g⁻¹).orderOf_eq u).trans hu
      have hz := order1512_zpowers_eq_of_order_three_in_seven_normalizer hG h36 P d hd hy hyo
      have hgInv : g⁻¹ ∈ W := by
        apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
        change (Subgroup.zpowers u).map (MulAut.conj g⁻¹).toMonoidHom = D
        rw [MonoidHom.map_zpowers]
        change Subgroup.zpowers ((MulAut.conj g⁻¹) u) = D
        rw [MulAut.conj_apply, inv_inv]
        exact hz
      have hgW : g ∈ W := by simpa only [inv_inv] using W.inv_mem hgInv
      exact ⟨⟨g, hgW⟩, hg⟩
  have hdvd : Nat.card (orbit W P) ∣ Nat.card W := by
    exact ⟨Nat.card (stabilizer W P), by
      simpa only [Nat.card_prod] using (Nat.card_congr (orbitProdStabilizerEquivGroup W P)).symm⟩
  rw [ho, hfixed] at hdvd
  exact (by decide : ¬ 15 ∣ 1512) (hG ▸ hdvd.trans W.card_subgroup_dvd_card)

end Erdos1160

/-- info: 'Erdos1160.order1512_three_not_dvd_seven_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1512_three_not_dvd_seven_centralizer

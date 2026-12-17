module

public import Erdos1160.SimpleAbelianSylowTransfer
public import Erdos1160.SylowCore

/-!
# Odd Sylow subgroups in a simple group of order 1040
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

/-- The Sylow five subgroups have order five and index 208. -/
theorem sylowFive_card_index_of_order1040 [Fact (Nat.Prime 5)] (hG : Nat.card G = 1040)
    (P : Sylow 5 G) : Nat.card P = 5 ∧ P.index = 208 :=
  sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 208) hG (by decide)

/-- The Sylow thirteen subgroups have order thirteen and index 80. -/
theorem sylowThirteen_card_index_of_order1040 [Fact (Nat.Prime 13)]
    (hG : Nat.card G = 1040) (P : Sylow 13 G) : Nat.card P = 13 ∧ P.index = 80 :=
  sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 80) hG (by decide)

omit [Finite G] in
private theorem order1040_sylow_proper {p : ℕ} (P : Sylow p G)
    (hP : Nat.card P ≠ Nat.card G) : (P : Subgroup G) ≠ ⊤ := by
  intro he
  exact hP (by rw [he, Subgroup.card_top])

variable [IsSimpleGroup G]

private theorem order1040_sylow_count_ne_one {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hP : Nat.card P = p) (hproper : (P : Subgroup G) ≠ ⊤) : Nat.card (Sylow p G) ≠ 1 := by
  intro hc
  let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hc.le
  let : (P : Subgroup G).Normal := P.normal_of_subsingleton
  have hbot := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G)).resolve_right hproper
  exact (Fact.out : p.Prime).ne_one (hP.symm.trans ((Subgroup.eq_bot_iff_card _).mp hbot))

private theorem order1040_sylow_normalizer_not_le_centralizer {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hP : Nat.card P = p) (hproper : (P : Subgroup G) ≠ ⊤) :
    ¬ Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
  intro h
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsMulCommutative P := (inferInstance : IsCyclic P).isMulCommutative
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp
    (hP.symm ▸ (Fact.out : p.Prime).one_lt)
  obtain ⟨x, hx⟩ := exists_ne (1 : P)
  have hxC : (x : G) ∈ Subgroup.centralizer (Subgroup.normalizer (P : Set G) : Set G) :=
    (Subgroup.le_centralizer_iff.mp h) x.property
  apply hx
  apply Subtype.ext
  exact eq_one_of_centralizes_abelian_sylow_normalizer P hproper x.property hxC

/-- A simple group of order 1040 has 26 Sylow five subgroups. -/
theorem order1040_simple_card_sylow_five [Fact (Nat.Prime 5)] (hG : Nat.card G = 1040) :
    Nat.card (Sylow 5 G) = 26 := by
  let P : Sylow 5 G := default
  obtain ⟨hP, hidx⟩ := sylowFive_card_index_of_order1040 hG P
  have hproper := order1040_sylow_proper P (by rw [hP, hG]; decide)
  have hd : Nat.card (Sylow 5 G) ∣ 208 := hidx ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 5 G
  have hchecked : ∀ d : Fin 209, d.val ∣ 208 → d.val ≡ 1 [MOD 5] →
      d.val = 1 ∨ d.val = 16 ∨ d.val = 26 := by decide +kernel
  rcases hchecked ⟨Nat.card (Sylow 5 G), Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm
    with h | h | h
  · exact (order1040_sylow_count_ne_one P hP hproper h).elim
  · change Nat.card (Sylow 5 G) = 16 at h
    exfalso
    apply order1040_sylow_normalizer_not_le_centralizer P hP hproper
    let N := Subgroup.normalizer (P : Set G)
    have hN : Nat.card N = 65 := by
      have hc := N.card_mul_index
      rw [← P.card_eq_index_normalizer, h, hG] at hc
      omega
    let f := (P : Subgroup G).normalizerMonoidHom
    let : IsCyclic P := isCyclic_of_prime_card hP
    have hA : Nat.card (MulAut P) = 4 := by
      rw [IsCyclic.card_mulAut, hP, Nat.totient_prime Nat.prime_five]
    intro g hg
    let x : N := ⟨g, hg⟩
    have h₁ : orderOf (f x) ∣ 65 := hN ▸ (orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)
    have h₂ : orderOf (f x) ∣ 4 := hA ▸ orderOf_dvd_natCard (f x)
    have hx : x ∈ f.ker := MonoidHom.mem_ker.mpr
      (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) h₁ h₂))
    change x ∈ (P : Subgroup G).normalizerMonoidHom.ker at hx
    rwa [Subgroup.normalizerMonoidHom_ker] at hx
  · exact h

/-- A simple group of order 1040 has 40 Sylow thirteen subgroups. -/
theorem order1040_simple_card_sylow_thirteen [Fact (Nat.Prime 13)]
    (hG : Nat.card G = 1040) : Nat.card (Sylow 13 G) = 40 := by
  let P : Sylow 13 G := default
  obtain ⟨hP, hidx⟩ := sylowThirteen_card_index_of_order1040 hG P
  have hproper := order1040_sylow_proper P (by rw [hP, hG]; decide)
  have hd : Nat.card (Sylow 13 G) ∣ 80 := hidx ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 13 G
  have hchecked : ∀ d : Fin 81, d.val ∣ 80 → d.val ≡ 1 [MOD 13] →
      d.val = 1 ∨ d.val = 40 := by decide +kernel
  rcases hchecked ⟨Nat.card (Sylow 13 G), Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm
    with h | h
  · exact (order1040_sylow_count_ne_one P hP hproper h).elim
  · exact h

/-- A Sylow five normalizer in a simple group of order 1040 has order 40. -/
theorem order1040_simple_card_normalizer_five [Fact (Nat.Prime 5)] (hG : Nat.card G = 1040)
    (P : Sylow 5 G) : Nat.card (Subgroup.normalizer (P : Set G)) = 40 := by
  have h := (Subgroup.normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, order1040_simple_card_sylow_five hG, hG] at h
  omega

/-- A Sylow thirteen normalizer in a simple group of order 1040 has order 26. -/
theorem order1040_simple_card_normalizer_thirteen [Fact (Nat.Prime 13)]
    (hG : Nat.card G = 1040) (P : Sylow 13 G) :
    Nat.card (Subgroup.normalizer (P : Set G)) = 26 := by
  have h := (Subgroup.normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, order1040_simple_card_sylow_thirteen hG, hG] at h
  omega

/-- A Sylow thirteen subgroup in a simple group of order 1040 is self-centralizing. -/
theorem order1040_simple_centralizer_sylow_thirteen [Fact (Nat.Prime 13)]
    (hG : Nat.card G = 1040) (P : Sylow 13 G) :
    Subgroup.centralizer (P : Set G) = (P : Subgroup G) := by
  let C := Subgroup.centralizer (P : Set G)
  let N := Subgroup.normalizer (P : Set G)
  have hP := (sylowThirteen_card_index_of_order1040 hG P).1
  have hproper := order1040_sylow_proper P (by rw [hP, hG]; decide)
  have hN := order1040_simple_card_normalizer_thirteen hG P
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsMulCommutative P := (inferInstance : IsCyclic P).isMulCommutative
  have hPC : (P : Subgroup G) ≤ C := P.le_centralizer
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer _
  have hCdiv : Nat.card C ∣ 26 := hN ▸ Subgroup.card_dvd_of_le hCN
  have hPdiv : 13 ∣ Nat.card C := hP ▸ Subgroup.card_dvd_of_le hPC
  have hchecked : ∀ d : Fin 27, d.val ∣ 26 → 13 ∣ d.val → d.val = 13 ∨ d.val = 26 := by
    decide +kernel
  rcases hchecked ⟨Nat.card C, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hCdiv)⟩ hCdiv hPdiv
    with hC | hC
  · exact (Subgroup.eq_of_le_of_card_ge hPC (hP.symm ▸ hC.le)).symm
  · have hEq : C = N := Subgroup.eq_of_le_of_card_ge hCN (hN.symm ▸ hC.ge)
    exact (order1040_sylow_normalizer_not_le_centralizer P hP hproper hEq.ge).elim

end Erdos1160

/-- info: 'Erdos1160.order1040_simple_card_sylow_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1040_simple_card_sylow_five

/-- info: 'Erdos1160.order1040_simple_centralizer_sylow_thirteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1040_simple_centralizer_sylow_thirteen

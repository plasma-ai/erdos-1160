module

public import Erdos1160.MarkedSylowAutomorphismCount
import Erdos1160.NormalAbelianHallCount
import Erdos1160.IndexPrimeSubgroupMark
import Erdos1160.Order8100CosetData
import Erdos1160.PrimeOrderGeneratorCensus

public section

open Subgroup Finset
namespace Erdos1160

theorem card_mulAut_le_sylow_one_generator {G : Type} [Group G] [Finite G]
    {n p a q : ℕ} (hp : p.Prime) (hG : Nat.card G = n)
    (hP : ∀ P : Sylow p G, Nat.card P = p ^ a)
    (P : Sylow p G) (y : G) (hy : orderOf y = q) (htop : P.toSubgroup ⊔ zpowers y = ⊤) :
    Nat.card (MulAut G) ≤ (n / p ^ a) * (p ^ a) ^ a * Nat.card {x : G // orderOf x = q} := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let B := Σ V : Sylow p G, (P →* V)
  let image (e : MulAut G) := (P.isPGroup'.map e.toMonoidHom).exists_le_sylow.choose
  let restrict (e : MulAut G) : P →* image e :=
    (e.toMonoidHom.comp P.toSubgroup.subtype).codRestrict (image e).toSubgroup
      (fun x => (P.isPGroup'.map e.toMonoidHom).exists_le_sylow.choose_spec ⟨x,x.property,rfl⟩)
  let code (e : MulAut G) : B × {x : G // orderOf x = q} := (⟨image e, restrict e⟩,⟨e y,(e.orderOf_eq y).trans hy⟩)
  have hi : Function.Injective code := by
    intro e f he
    have h1 : P.toSubgroup ≤ e.toMonoidHom.eqLocus f.toMonoidHom := by
      intro x hx
      exact congrArg (fun v : B × {x : G // orderOf x = q} => (v.1.2 ⟨x,hx⟩ : G)) he
    have h2 : zpowers y ≤ e.toMonoidHom.eqLocus f.toMonoidHom :=
      zpowers_le.mpr (congrArg (fun v : B × {x : G // orderOf x = q} => v.2.val) he)
    have hl : P.toSubgroup ⊔ zpowers y ≤ e.toMonoidHom.eqLocus f.toMonoidHom := sup_le h1 h2
    rw [htop] at hl
    exact MulEquiv.ext fun x => hl (mem_top x)
  let : Fintype (Sylow p G) := Fintype.ofFinite _
  let (V : Sylow p G) : Finite (P →* V) := Finite.of_injective _ DFunLike.coe_injective
  let (V : Sylow p G) : Fintype (P →* V) := Fintype.ofFinite _
  have hB : Nat.card B ≤ (n / p ^ a) * (p ^ a) ^ a := by
    rw [show B = (Σ V : Sylow p G, P →* V) from rfl, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hV (V : Sylow p G) : Fintype.card (P →* V) ≤ (p ^ a) ^ a := by
      rw [← Nat.card_eq_fintype_card]
      have hh := card_monoidHom_le_pow_rank (P := P) (Q := V)
      rw [hP V] at hh
      exact hh.trans (Nat.pow_le_pow_right (Nat.pow_pos hp.pos) (rank_le_of_card_prime_pow P hp (hP P)))
    have hsum := sum_le_sum (s := univ) (fun V _ => hV V)
    rw [sum_const, nsmul_eq_mul,card_univ,Fintype.card_eq_nat_card] at hsum
    have hindex := Nat.le_of_dvd (show 0 < P.index by rw [Subgroup.index_eq_card]; exact Nat.card_pos) P.card_dvd_index
    rw [Subgroup.index_eq_card_div, hG, hP P] at hindex
    exact hsum.trans (Nat.mul_le_mul_right _ hindex)
  have h := Nat.card_le_card_of_injective code hi
  rw [Nat.card_prod] at h
  exact h.trans (Nat.mul_le_mul_right _ hB)


open SeedThirteen.Order8100 in
theorem card_mulAut_order8100_le {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 8100) :
    Nat.card (MulAut G) ≤ 100 * 81 ^ 4 * 1944 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let T : Sylow 3 G := default
  let m := MulEquiv.refl (T : Type)
  obtain ⟨L,hL,hd⟩ := exists_large_line_orbit G hG
  let := lineAction m L
  obtain ⟨hgap,_⟩ := CosetData.coset_cover (A := T) hd (fun x => orbit_sizes m hG x hd)
  obtain ⟨y,hy,hgen⟩ := line_generator m hG hL hgap
  have h := card_mulAut_le_sylow_one_generator (a := 4) (by decide) hG (three_card hG) T y hy hgen
  have hc (Q : Sylow 5 G) : Nat.card Q = 25 ∧ Q.index = 324 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 324) hG (by decide)
  have h81 : Nat.card (Sylow 5 G) ≤ 81 := by
    let Q : Sylow 5 G := default
    have hdvd : Nat.card (Sylow 5 G) ∣ 324 := (hc Q).2 ▸ Q.card_dvd_index
    have htest : ∀ d ∈ SeedThirteen.socleFactoredDivisors 324, d ≡ 1 [MOD 5] → d ≤ 81 := by decide +kernel
    exact htest _ (SeedThirteen.socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hdvd,by decide⟩)
      (card_sylow_modEq_one 5 G)
  exact h.trans (Nat.mul_le_mul_left _ ((card_prime_order_elements_le_sylow_mul (fun Q => (hc Q).1)).trans
    (Nat.mul_le_mul_right _ h81)))

end Erdos1160

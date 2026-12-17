module

public import Erdos1160.Order1944AlternatingQuotientMarking
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.NormalSylowTwoExtensionCount
import Erdos1160.Order1944AlternatingQuotientCount
import Erdos1160.OrderEightyOne
import Erdos1160.OrderEightyOneAutomorphismOrder
import Erdos1160.OrderEightyOneInvolutionBudget

/-!
# The alternating quotient branch at order 1944
-/

@[expose] public section

namespace Erdos1160

local instance order1944Alternating_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order1944Alternating_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The quotient has a normal Sylow two subgroup and is a central
double cover of the alternating group on four letters. -/
def HasOrder1944AlternatingQuotient (Q : FiniteGrp.{0}) : Prop :=
  HasNormalSylowTwo Q ∧ ∃ π : Q →* alternatingGroup (Fin 4), Function.Surjective π ∧
    Nat.card π.ker = 2 ∧ π.ker ≤ Subgroup.center Q

private theorem gWith_extension_fixed_quotient_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 24)
    (hA : HasOrder1944AlternatingQuotient Q) :
    gWith (ExtensionOfKernelOrder 81 Q) (81 * 24) ≤ 8177579801568 := by
  obtain ⟨⟨P, hP⟩, π, hπ, hπK, hπcentral⟩ := hA
  let : P.toSubgroup.Normal := hP
  obtain ⟨z, v, w, hz, _, hv, hw, _, _, hv2, _, hw2, hgen⟩ :=
    order1944_alternating_quotient_marking hQ P hP π hπ hπK hπcentral
  let c : P := ⟨v, hv⟩
  let u : P := ⟨w, hw⟩
  let δ := MulAut.conjNormal (H := P.toSubgroup) z
  have hPcard : Nat.card P = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 3) hQ (by decide)).1
  have hcard : Nat.card Q = Nat.card P * 3 := by rw [hPcard, hQ]
  have hz3 : z ^ 3 = 1 := hz ▸ pow_orderOf_eq_one z
  have hZcard : Nat.card (Subgroup.zpowers z) = 3 := (Nat.card_zpowers z).trans hz
  have hgenQ : P.toSubgroup ⊔ Subgroup.zpowers z = ⊤ :=
    (Subgroup.isComplement'_of_coprime (by rw [hPcard, hZcard, hQ])
      (by rw [hPcard, hZcard]; decide) : P.toSubgroup.IsComplement' (Subgroup.zpowers z)).sup_eq_top
  have hgenP : Subgroup.closure ({u, δ u, c} : Set P) = ⊤ := by
    apply Subgroup.map_injective P.toSubgroup.subtype_injective
    rw [MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype]
    simpa only [Set.image_insert_eq, Set.image_singleton, Subgroup.subtype_apply,
      MulAut.conjNormal_apply, u, c, δ] using hgen
  have hu : u ^ 2 = 1 ∨ u ^ 2 = c := hw2.imp Subtype.ext Subtype.ext
  have hc : c ^ 2 = 1 := Subtype.ext hv2
  let E₀ := FiniteGrp.of ElementaryTernaryEightyOne
  have hE₀ : Nat.card E₀ = 81 := by
    change Nat.card ElementaryTernaryEightyOne = 81
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    decide
  let A := fun G : FiniteGrp.{0} => Nonempty (GroupExtension E₀ G Q)
  let R := fun N : FiniteGrp.{0} => ¬ Nonempty (N ≃* E₀)
  let B := fun G : FiniteGrp.{0} => ∃ N : FiniteGrp.{0}, Nat.card N = 81 ∧ R N ∧
    Nonempty (GroupExtension N G Q)
  have hfixed (N : FiniteGrp.{0}) (hN : Nat.card N = 81) (S : Sylow 2 (MulAut N)) :=
    gWith_normal_sylow_two_quotient_extension_le N Q (IsPGroup.of_card (n := 4) hN) P hz3
      hcard hgenQ hgenP hu hc S
  have hEA : gWith A (81 * 24) ≤ 5313767546880 := by
    let S : Sylow 2 (MulAut E₀) := default
    have h := hfixed E₀ hE₀ S
    rw [hE₀, hQ] at h
    have hs := (order_eighty_one_aut_sylow_two_sq_eq_one_le hE₀ S).1
    have hcap := (order_eighty_one_aut_sylow_two_le hE₀ S).1
    have hAut : Nat.card (MulAut E₀) ≤ 24261120 := card_mulAut_elementary_ternary_eighty_one.le
    have hm : max (Nat.card {s : S // s ^ 2 = 1} ^ 2) (Nat.card S) ≤ 2704 :=
      max_le (Nat.pow_le_pow_left hs 2) (hcap.trans (by decide))
    exact h.trans (Nat.mul_le_mul hm (Nat.mul_le_mul_right 81 hAut))
  have hNbound (N : FiniteGrp.{0}) (hN : Nat.card N = 81) (hR : R N) :
      gWith (fun G : FiniteGrp.{0} => Nonempty (GroupExtension N G Q)) (81 * 24) ≤ 6198727824 := by
    let S : Sylow 2 (MulAut N) := default
    have h := hfixed N hN S
    rw [hN, hQ] at h
    have hs := (order_eighty_one_aut_sylow_two_sq_eq_one_le hN S).2 hR
    have hcap := (order_eighty_one_aut_sylow_two_le hN S).2 hR
    have hAut := card_mulAut_order_eighty_one_le_of_not_elementary hN hR
    have hm : max (Nat.card {s : S // s ^ 2 = 1} ^ 2) (Nat.card S) ≤ 144 :=
      max_le (Nat.pow_le_pow_left hs 2) (hcap.trans (by decide))
    exact h.trans (Nat.mul_le_mul hm (Nat.mul_le_mul_right 81 hAut))
  have hRcard : gWith R 81 ≤ 462 :=
    (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 81)).trans g_eighty_one_le
  have hNB : gWith B (81 * 24) ≤ 2863812254688 := by
    have h := gWith_by_restricted_kernel_le R (fun N G => Nonempty (GroupExtension N G Q))
      81 (81 * 24) 6198727824 (fun _ _ _ e h => ⟨changeKernel e h.some⟩) hNbound
    exact h.trans (Nat.mul_le_mul_right _ hRcard)
  have hcover : classesWith (ExtensionOfKernelOrder 81 Q) (81 * 24) ⊆
      classesWith A (81 * 24) ∪ classesWith B (81 * 24) := by
    rintro _ ⟨G, ⟨hG, N, hN, ⟨S⟩⟩, rfl⟩
    by_cases he : Nonempty (N ≃* E₀)
    · exact Or.inl ⟨G, ⟨hG, ⟨changeKernel he.some.symm S⟩⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hN, he, ⟨S⟩⟩, rfl⟩
  calc
    _ ≤ _ := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ 8177579801568 := Nat.add_le_add hEA hNB

/-- At most 16,355,159,603,136 isomorphism classes have order 1944 and the
alternating double cover quotient with kernel of order 81. -/
theorem gWith_order1944_alternating_le :
    gWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = 24 ∧ HasOrder1944AlternatingQuotient Q ∧
      ExtensionOfKernelOrder 81 Q E) 1944 ≤ 16355159603136 := by
  have hcount : gWith HasOrder1944AlternatingQuotient 24 ≤ 2 :=
    gWith_order1944_alternating_quotients_le
  exact (gWith_extensionOfKernelOrder_by_restricted_quotient_le HasOrder1944AlternatingQuotient
    81 24 8177579801568 gWith_extension_fixed_quotient_le).trans (Nat.mul_le_mul_right _ hcount)

end Erdos1160

/-- info: 'Erdos1160.gWith_order1944_alternating_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1944_alternating_le

module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.SolvableOrderTwoHundredForty
import all Erdos1160.GroupExtensionQuotientCount
import Erdos1160.BinaryFourInvolutions
import Erdos1160.OrderFourHundredEightyNormalTwo
import Erdos1160.OrderThirtySharp

/-!
# Elementary abelian kernels of order sixteen at order 480

An action of the quotient of order thirty is determined by its restriction
to the cyclic odd Hall subgroup and its value on a Sylow two generator.
Transfer then reduces the extension data to one relator defect.
-/

@[expose] public section

namespace Erdos1160

private abbrev Kernel := Multiplicative (Fin 4 → ZMod 2)

private theorem card_kernel : Nat.card Kernel = 16 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  decide

private theorem quotient_action_cover (Q : FiniteGrp.{0}) (H T : Subgroup Q)
    (hH : Nat.card H = 15) (hT : Nat.card T = 2)
    (hcomp : T.IsComplement' H) {I : ℕ}
    (hI : Nat.card {a : MulAut Kernel // a ^ 2 = 1} ≤ I) :
    ∃ A : Set (Q →* MulAut Kernel), Nat.card A ≤ 45 * I ∧
      ∀ f : Q →* MulAut Kernel, ∃ u : MulAut Kernel, (MulAut.conj u).toMonoidHom.comp f ∈ A := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut Kernel) :=
    Finite.of_injective (fun a : MulAut Kernel => (a : Kernel → Kernel)) DFunLike.coe_injective
  let : Finite (Q →* MulAut Kernel) :=
    Finite.of_injective (fun f : Q →* MulAut Kernel => (f : Q → MulAut Kernel)) DFunLike.coe_injective
  let : Finite (H →* MulAut Kernel) :=
    Finite.of_injective (fun f : H →* MulAut Kernel => (f : H → MulAut Kernel)) DFunLike.coe_injective
  obtain ⟨A, hA, hcover⟩ := exists_fifteen_action_cover_of_small_binary_kernel
    (a := 4) card_kernel (by decide) hH
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := T) 2 (by rw [hT])
  have horder : orderOf (t : Q) = 2 := (Subgroup.orderOf_coe t).trans ht
  have ht2 : (t : Q) ^ 2 = 1 := horder ▸ pow_orderOf_eq_one (t : Q)
  have hz : Subgroup.zpowers (t : Q) = T := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr t.property)
    rw [Nat.card_zpowers, horder, hT]
  let res (f : Q →* MulAut Kernel) := f.comp H.subtype
  let B : Set (Q →* MulAut Kernel) := {f | A (res f)}
  let code (f : B) : {φ // A φ} × {a : MulAut Kernel // a ^ 2 = 1} :=
    (⟨res f.val, f.property⟩, ⟨f.val t, by rw [← map_pow, ht2, map_one]⟩)
  have hcode : Function.Injective code := by
    intro f g h
    apply Subtype.ext
    have hres : res f.val = res g.val := congrArg (fun z => z.1.val) h
    have htfg : f.val t = g.val t := congrArg (fun z => z.2.val) h
    have hHle : H ≤ f.val.eqLocus g.val := by
      intro x hx
      exact DFunLike.congr_fun hres (⟨x, hx⟩ : H)
    have hTle : T ≤ f.val.eqLocus g.val :=
      hz ▸ Subgroup.zpowers_le.mpr htfg
    have htop : (⊤ : Subgroup Q) ≤ f.val.eqLocus g.val :=
      hcomp.sup_eq_top ▸ sup_le hTle hHle
    exact MonoidHom.ext fun x => htop (Subgroup.mem_top x)
  refine ⟨B, ?_, fun f => ?_⟩
  · calc
      _ ≤ Nat.card ({φ // A φ} × {a : MulAut Kernel // a ^ 2 = 1}) :=
        Nat.card_le_card_of_injective code hcode
      _ ≤ _ := by rw [Nat.card_prod]; exact Nat.mul_le_mul hA hI
  · obtain ⟨u, hu⟩ := hcover (res f)
    exact ⟨u, by simpa only [B, Set.mem_ofPred_eq, res, MonoidHom.comp_assoc] using hu⟩

private theorem gWith_elementary_sixteen_extensions_of_card_thirty_le
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 30)
    {I : ℕ}
    (hI : Nat.card {a : MulAut Kernel // a ^ 2 = 1} ≤ I) :
    gWith (fun E => Nonempty (GroupExtension Kernel E Q)) 480 ≤ 45 * I * 16 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T : Sylow 2 Q := default
  obtain ⟨H, _, hH, _, hT, hcomp⟩ := exists_cyclic_fifteen_sylow_complement_of_card_thirty T hQ
  obtain ⟨A, hA, hCover⟩ := quotient_action_cover Q H T hH hT hcomp hI
  have hidx : (Nat.card Kernel).Coprime (T : Subgroup Q).index := by
    rw [card_kernel, (T : Subgroup Q).index_eq_card_div, hQ, hT]
    decide
  have h := gWith_abelian_extension_le_of_action_cover Kernel Q (p := 2) (n := 1)
    (T : Subgroup Q) hT hidx A (fun _ S => hCover S.quotientAction)
  rw [card_kernel, hQ] at h
  exact h.trans (Nat.mul_le_mul_right 16 hA)

/-- At most 3,165,120 classes of order 480 have a normal elementary abelian subgroup
of order sixteen. -/
theorem gWith_normal_elementary_sixteen_four_hundred_eighty_le :
    gWith HasNormalElementarySixteen 480 ≤ 3165120 := by
  have he := gWith_by_kernel_le
    (fun Q E => Nonempty (GroupExtension Kernel E Q)) 30 480 (45 * 1099 * 16)
    (by
      rintro Q Q' E e ⟨S⟩
      exact ⟨changeQuotient e.symm S⟩)
    (fun Q hQ => gWith_elementary_sixteen_extensions_of_card_thirty_le Q hQ
      card_square_one_mulAut_elementary_sixteen_le)
  have hcover : classesWith HasNormalElementarySixteen 480 ⊆
      classesWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = 30 ∧
        Nonempty (GroupExtension Kernel E Q)) 480 := by
    rintro _ ⟨E, ⟨hE, N, hNnormal, ⟨e⟩⟩, rfl⟩
    let : N.Normal := hNnormal
    have hN : Nat.card N = 16 := (Nat.card_congr e.toEquiv).trans card_kernel
    let Q := FiniteGrp.of (E ⧸ N)
    have hQ : Nat.card Q = 30 := by
      change Nat.card (E ⧸ N) = 30
      rw [← N.index_eq_card, N.index_eq_card_div, hE, hN]
    exact ⟨E, ⟨hE, Q, hQ, ⟨changeKernel e.symm (extensionOfQuotient N (MulEquiv.refl _))⟩⟩, rfl⟩
  exact ((Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans he).trans
    (Nat.mul_le_mul_right _ g_thirty_le_four)

/-- info: 'Erdos1160.gWith_normal_elementary_sixteen_four_hundred_eighty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normal_elementary_sixteen_four_hundred_eighty_le

end Erdos1160

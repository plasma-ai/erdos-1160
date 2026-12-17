module

public import Erdos1160.NormalPrime
public import Erdos1160.NormalPrimeCoreCharacteristic
public import Erdos1160.SylowCore

/-!
# Lifting the order-three complement at odd part 27
-/

@[expose] public section

namespace Erdos1160

private theorem card_preimage_ker {G Q : Type} [Group G] [Group Q] [Finite G]
    (f : G →* Q) (A : Subgroup Q) :
    Nat.card (f.subgroupComap A).ker = Nat.card f.ker := by
  have hle : f.ker ≤ A.comap f := fun x hx => by
    change f x ∈ A
    rw [MonoidHom.mem_ker.mp hx]
    exact A.one_mem
  have hker : (f.subgroupComap A).ker = f.ker.subgroupOf (A.comap f) := by
    ext x
    change (⟨f x, x.property⟩ : A) = 1 ↔ f x = 1
    exact Subtype.ext_iff
  rw [hker]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv

private theorem preimage_surjective {G Q : Type} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (A : Subgroup Q) :
    Function.Surjective (f.subgroupComap A) := by
  intro y
  obtain ⟨x, hx⟩ := hf y
  exact ⟨⟨x, show f x ∈ A from hx.symm ▸ y.property⟩, Subtype.ext hx⟩

private theorem card_preimage {G Q : Type} [Group G] [Group Q] [Finite G]
    (f : G →* Q) (hf : Function.Surjective f) (A : Subgroup Q) :
    Nat.card (A.comap f) = Nat.card A * Nat.card f.ker := by
  let q := f.subgroupComap A
  have hn := q.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q
    (preimage_surjective f hf A)).toEquiv, card_preimage_ker] at hn
  exact hn

private theorem exists_complement_lift {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q]
    (f : G →* Q) (hf : Function.Surjective f) (r : ℕ) (hker : Nat.card f.ker = 2 ^ r)
    (Y T : Subgroup Q) (hYT : Y.IsComplement' T) (hT : Nat.card T = 3) :
    ∃ C : Subgroup G, Nat.card C = 3 ∧ (Y.comap f).IsComplement' C := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := T.comap f
  let P : Sylow 3 A := Classical.choice inferInstance
  let C := P.toSubgroup.map A.subtype
  have hA : Nat.card A = 3 ^ 1 * 2 ^ r := by
    rw [card_preimage f hf T, hT, hker, pow_one]
  have hcop : ¬ 3 ∣ 2 ^ r := fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hP : Nat.card P = 3 :=
    ((sylow_card_index_of_card_eq_prime_pow_mul P hA hcop).1).trans (pow_one _)
  have hC : Nat.card C = 3 :=
    (Subgroup.card_map_of_injective A.subtype_injective).trans hP
  have hd : Disjoint (Y.comap f) C := by
    rw [disjoint_iff_inf_le]
    intro x hx
    have hxY : f x ∈ Y := hx.1
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hx.2
    have hxT : f z.val ∈ T := z.property
    have hfz : f z.val = 1 := by
      have ht : f z.val ∈ Y ⊓ T := ⟨hxY, hxT⟩
      exact Subgroup.mem_bot.mp (disjoint_iff_inf_le.mp hYT.disjoint ht)
    have hzker : z ∈ (f.subgroupComap T).ker := by
      apply MonoidHom.mem_ker.mpr
      exact Subtype.ext hfz
    have hpker : Disjoint P.toSubgroup (f.subgroupComap T).ker := by
      apply Subgroup.disjoint_of_coprime_natCard
      rw [show Nat.card P.toSubgroup = 3 from hP, card_preimage_ker, hker]
      exact (by decide : Nat.Coprime 3 2).pow_right r
    have hz1 : z = 1 := Subgroup.mem_bot.mp (disjoint_iff_inf_le.mp hpker ⟨hz, hzker⟩)
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hz1)
  refine ⟨C, hC, Subgroup.isComplement'_of_card_mul_and_disjoint ?_ hd⟩
  rw [card_preimage f hf Y, hker, hC, mul_right_comm, ← hT, hYT.card_mul_card]
  have hG := f.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv, hker] at hG
  exact hG.symm

private def subgroup_preimage_right_equiv {Q D H : Type} [Group Q] [Group D] [Group H]
    {φ : H →* MulAut D} (e : Q ≃* D ⋊[φ] H) (K : Subgroup H) :
    K.comap (SemidirectProduct.rightHom.comp e.toMonoidHom) ≃* D ⋊[φ.comp K.subtype] K where
  toFun x := ⟨(e x.val).left, ⟨(e x.val).right, x.property⟩⟩
  invFun x := ⟨e.symm ⟨x.left, x.right.val⟩, by
    change (e (e.symm ⟨x.left, x.right.val⟩)).right ∈ K
    rw [e.apply_symm_apply]
    exact x.right.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := by
    apply SemidirectProduct.ext
    · change (e (e.symm ⟨x.left, x.right.val⟩)).left = x.left
      rw [e.apply_symm_apply]
    · apply Subtype.ext
      change (e (e.symm ⟨x.left, x.right.val⟩)).right = x.right.val
      rw [e.apply_symm_apply]
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change (e (x.val * y.val)).left = _
      rw [map_mul]
      rfl
    · apply Subtype.ext
      change (e (x.val * y.val)).right = _
      rw [map_mul]
      rfl

/-- If the quotient splits over a group of order nine with an order-24
complement having normal Sylow two, the order-three factor lifts across
the binary kernel. The preimage of the index-three subgroup retains its
split quotient and its characteristic binary kernel. -/
theorem exists_order_twenty_seven_split_lift {G Q D H : Type}
    [Group G] [Finite G] [Group Q] [Finite Q] [Group D] [Finite D] [Group H] [Finite H]
    (f : G →* Q) (hf : Function.Surjective f) (r : ℕ) (hker : Nat.card f.ker = 2 ^ r)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥)
    {φ : H →* MulAut D} (e : Q ≃* D ⋊[φ] H) (hD : Nat.card D = 9) (hH : Nat.card H = 24)
    (K : Subgroup H) [K.Normal] (hK : Nat.card K = 8) :
    ∃ L : Subgroup G, Nat.card L = 72 * 2 ^ r ∧
      (∃ (N : Subgroup L) (hN : N.Characteristic), letI := hN
        Nat.card N = 2 ^ r ∧ Nonempty (L ⧸ N ≃* D ⋊[φ.comp K.subtype] K)) ∧
      ∃ ψ : CyclicPrime 3 →* MulAut L, Nonempty (G ≃* L ⋊[ψ] CyclicPrime 3) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := (SemidirectProduct.rightHom : D ⋊[φ] H →* H).comp e.toMonoidHom
  let Y := K.comap F
  let : Y.Normal := inferInstanceAs (K.comap F).Normal
  let Ymodel := subgroup_preimage_right_equiv e K
  have hY : Nat.card Y = 72 := by
    rw [Nat.card_congr Ymodel.toEquiv, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hD, hK]
  let P : Sylow 3 H := Classical.choice inferInstance
  have hP : Nat.card P = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 8) hH (by decide)).1
  let i : H →* Q := e.symm.toMonoidHom.comp SemidirectProduct.inr
  have hi (x : H) : F (i x) = x := by simp [F, i]
  have hii : Function.Injective i := fun x y h => by simpa only [hi] using congrArg F h
  let T := P.toSubgroup.map i
  have hT : Nat.card T = 3 := (Subgroup.card_map_of_injective hii).trans hP
  have hKP : Disjoint K P.toSubgroup := by
    apply Subgroup.disjoint_of_coprime_natCard
    rw [hK, show Nat.card P.toSubgroup = 3 from hP]
    decide
  have hYT : Y.IsComplement' T := by
    apply Subgroup.isComplement'_of_card_mul_and_disjoint
    · rw [hY, hT, Nat.card_congr e.toEquiv, Nat.card_congr SemidirectProduct.equivProd,
        Nat.card_prod, hD, hH]
    · rw [disjoint_iff_inf_le]
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hx.2
      have hzK : z ∈ K := hi z ▸ hx.1
      have hz1 : z = 1 := Subgroup.mem_bot.mp (disjoint_iff_inf_le.mp hKP ⟨hzK, hz⟩)
      rw [hz1, map_one]
      exact Subgroup.one_mem _
  let L := Y.comap f
  let : L.Normal := inferInstanceAs (Y.comap f).Normal
  let q := f.subgroupComap Y
  have hq := preimage_surjective f hf Y
  have hN : Nat.card q.ker = 2 ^ r := (card_preimage_ker f Y).trans hker
  have hchar := characteristic_ker_of_no_normal_p_subgroup q hq (IsPGroup.of_card hN)
    (fun B hB hBp => by
      let : B.Normal := hB
      exact no_normal_p_subgroup_of_normal_subgroup Y hcore B hBp)
  obtain ⟨C, hC, hc⟩ := exists_complement_lift f hf r hker Y T hYT hT
  let eC : C ≃* CyclicPrime 3 := mulEquivOfPrimeCardEq hC (by simp [CyclicPrime])
  let w := (SemidirectProduct.mulEquivSubgroup hc).symm.trans
    (SemidirectProduct.congr' (MulEquiv.refl L) eC)
  refine ⟨L, ?_, ⟨q.ker, hchar, hN, ⟨?_⟩⟩, _, ⟨w⟩⟩
  · rw [card_preimage f hf Y, hY, hker]
  · exact (QuotientGroup.quotientKerEquivOfSurjective q hq).trans Ymodel

end Erdos1160

/-- info: 'Erdos1160.exists_order_twenty_seven_split_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order_twenty_seven_split_lift

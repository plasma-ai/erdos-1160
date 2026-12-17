module

public import Erdos1160.GroupExtensionCount
import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.Group

/-!
# Comparing central extensions by transfer

A common section rule over a subgroup of the quotient defines a character on
the corresponding subgroup of the fiber product. When the index acts
invertibly on the kernel, transfer gives a character on the full fiber
product that separates both copies of the kernel.
-/

@[expose] public section

namespace GroupExtension.Section

variable {N E E' Q : Type*} [CommGroup N] [Group E] [Group E'] [Group Q]
variable {S : GroupExtension N E Q} {T : GroupExtension N E' Q}

private theorem conjAct_apply_eq_of_central (hc : ∀ n e, Commute (S.inl n) e)
    (e : E) (n : N) : S.conjAct e n = n := by
  apply S.inl_injective
  rw [S.inl_conjAct_comm, ← (hc n e).eq, mul_assoc, mul_inv_cancel, mul_one]

private theorem kernelCoordinate_mul_of_central (s : S.Section)
    (hc : ∀ n e, Commute (S.inl n) e) (x y : E) :
    s.kernelCoordinate (x * y) =
      s.kernelCoordinate x * s.kernelCoordinate y * s.factorSet (S.rightHom x) (S.rightHom y) := by
  obtain ⟨⟨n, q⟩, rfl⟩ := s.coordinateEquiv.surjective x
  obtain ⟨⟨m, r⟩, rfl⟩ := s.coordinateEquiv.surjective y
  have hx := s.coordinateEquiv.symm_apply_apply (n, q)
  have hy := s.coordinateEquiv.symm_apply_apply (m, r)
  rw [← s.coordinateEquiv_mul]
  change (s.coordinateEquiv.symm _).1 = (s.coordinateEquiv.symm _).1 *
    (s.coordinateEquiv.symm _).1 * s.factorSet (s.coordinateEquiv.symm _).2 (s.coordinateEquiv.symm _).2
  rw [Equiv.symm_apply_apply, hx, hy, conjAct_apply_eq_of_central hc]

private theorem kernelCoordinate_apply_inl (s : S.Section) (hs : s 1 = 1) (n : N) :
    s.kernelCoordinate (S.inl n) = n := by
  have h : s.coordinateEquiv (n, 1) = S.inl n := by
    change S.inl n * s 1 = S.inl n
    rw [hs, mul_one]
  change (s.coordinateEquiv.symm (S.inl n)).1 = n
  rw [← h, Equiv.symm_apply_apply]

/-- Equal factor sets on a subgroup suffice when raising to its index is bijective on the
central kernel. The resulting isomorphism uses the kernel of the corrected transfer map. -/
theorem mulEquiv_of_same_central_data_on_subgroup_of_pow_bijective [Finite Q]
    (s : S.Section) (t : T.Section) (hs : s 1 = 1) (ht : t 1 = 1)
    (hsC : ∀ n e, Commute (S.inl n) e) (htC : ∀ n e, Commute (T.inl n) e)
    (P : Subgroup Q) (hp : Function.Bijective (fun n : N => n ^ P.index))
    (hFactors : ∀ q r : Q, q ∈ P → r ∈ P → s.factorSet q r = t.factorSet q r) :
    Nonempty (E ≃* E') := by
  classical
  let F := (S.rightHom.comp (MonoidHom.fst E E')).eqLocus (T.rightHom.comp (MonoidHom.snd E E'))
  let a : F →* E := (MonoidHom.fst E E').comp F.subtype
  let b : F →* E' := (MonoidHom.snd E E').comp F.subtype
  let d : F →* Q := S.rightHom.comp a
  have hmatch (x : F) : d x = T.rightHom (b x) := x.property
  have hd : Function.Surjective d := by
    intro q
    obtain ⟨x, hx⟩ := S.rightHom_surjective q
    obtain ⟨y, hy⟩ := T.rightHom_surjective q
    exact ⟨⟨(x, y), hx.trans hy.symm⟩, hx⟩
  let H := P.comap d
  have hH : H.index = P.index := P.index_comap_of_surjective hd
  let : H.FiniteIndex := ⟨by rw [hH]; exact Subgroup.index_ne_zero_of_finite⟩
  let χ : H →* N :=
    { toFun := fun x => s.kernelCoordinate (a x) / t.kernelCoordinate (b x)
      map_one' := by
        change s.kernelCoordinate (a (1 : F)) / t.kernelCoordinate (b (1 : F)) = 1
        rw [map_one, map_one, ← S.inl.map_one, ← T.inl.map_one,
          kernelCoordinate_apply_inl s hs, kernelCoordinate_apply_inl t ht, div_one]
      map_mul' := by
        intro x y
        change s.kernelCoordinate (a (x.1 * y.1)) / t.kernelCoordinate (b (x.1 * y.1)) = _
        rw [map_mul, map_mul, kernelCoordinate_mul_of_central s hsC,
          kernelCoordinate_mul_of_central t htC]
        change _ * _ * s.factorSet (d x) (d y) / (_ * _ * t.factorSet _ _) = _
        rw [← hmatch x, ← hmatch y, hFactors _ _ x.property y.property]
        rw [mul_div_mul_right_eq_div, mul_div_mul_comm] }
  let η : N ≃* N := MulEquiv.ofBijective (powMonoidHom P.index) hp
  let χ' := η.symm.toMonoidHom.comp χ.transfer
  let j (n : N) : F := ⟨(S.inl n, 1), by
    change S.rightHom (S.inl n) = T.rightHom 1
    simp⟩
  let j' (n : N) : F := ⟨(1, T.inl n), by
    change S.rightHom 1 = T.rightHom (T.inl n)
    simp⟩
  have hj : ∀ n f, Commute (j n) f := by
    intro n f
    apply Subtype.ext
    exact Prod.ext (hsC n (a f)).eq (one_mul _ |>.trans (mul_one _).symm)
  have hj' : ∀ n f, Commute (j' n) f := by
    intro n f
    apply Subtype.ext
    exact Prod.ext (one_mul _ |>.trans (mul_one _).symm) (htC n (b f)).eq
  have haxis (g : F) (hg : g ∈ H) (hcentral : ∀ f : F, Commute g f) :
      χ' g = χ ⟨g, hg⟩ := by
    have key (k : ℕ) (f : F) (_ : f⁻¹ * g ^ k * f ∈ H) :
        f⁻¹ * g ^ k * f = g ^ k := by
      rw [← ((hcentral f⁻¹).pow_left k).eq, mul_assoc, inv_mul_cancel, mul_one]
    change η.symm (χ.transfer g) = χ ⟨g, hg⟩
    have hpow :
        (⟨g ^ H.index, MonoidHom.transfer_eq_pow_aux g key⟩ : H) = (⟨g, hg⟩ : H) ^ H.index :=
      Subtype.ext rfl
    rw [MonoidHom.transfer_eq_pow χ g key, hpow, map_pow, hH]
    exact η.symm_apply_apply _
  have hjapply (n : N) : χ' (j n) = n := by
    have hjH : j n ∈ H := by
      change S.rightHom (S.inl n) ∈ P
      simp
    rw [haxis (j n) hjH (hj n)]
    change s.kernelCoordinate (S.inl n) / t.kernelCoordinate 1 = n
    rw [← T.inl.map_one, kernelCoordinate_apply_inl s hs,
      kernelCoordinate_apply_inl t ht, div_one]
  have hj'apply (n : N) : χ' (j' n) = n⁻¹ := by
    have hjH : j' n ∈ H := by
      change S.rightHom 1 ∈ P
      simp
    rw [haxis (j' n) hjH (hj' n)]
    change s.kernelCoordinate 1 / t.kernelCoordinate (T.inl n) = n⁻¹
    rw [← S.inl.map_one, kernelCoordinate_apply_inl s hs,
      kernelCoordinate_apply_inl t ht, one_div]
  let a₀ := a.comp χ'.ker.subtype
  let b₀ := b.comp χ'.ker.subtype
  have ha₀_sur : Function.Surjective a₀ := by
    intro x
    obtain ⟨y, hy⟩ := T.rightHom_surjective (S.rightHom x)
    let f : F := ⟨(x, y), hy.symm⟩
    refine ⟨⟨f * j' (χ' f), ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, hj'apply, mul_inv_cancel]
    · change x * 1 = x
      rw [mul_one]
  have hb₀_sur : Function.Surjective b₀ := by
    intro y
    obtain ⟨x, hx⟩ := S.rightHom_surjective (T.rightHom y)
    let f : F := ⟨(x, y), hx⟩
    refine ⟨⟨f * j ((χ' f)⁻¹), ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, hjapply, mul_inv_cancel]
    · change y * 1 = y
      rw [mul_one]
  have ha₀_inj : Function.Injective a₀ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hax : a x = 1 := MonoidHom.mem_ker.mp hx
    have hbx : b x ∈ T.inl.range := by
      rw [T.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← hmatch x]
      change S.rightHom (a x) = 1
      rw [hax, map_one]
    obtain ⟨n, hn⟩ := hbx
    have hxj : x.1 = j' n := Subtype.ext (Prod.ext hax hn.symm)
    have hn' : n⁻¹ = 1 := by
      rw [← hj'apply, ← hxj]
      exact x.property
    rw [inv_eq_one] at hn'
    change x = 1
    apply Subtype.ext
    rw [hxj, hn']
    exact Subtype.ext (Prod.ext rfl (T.inl.map_one))
  have hb₀_inj : Function.Injective b₀ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hbx : b x = 1 := MonoidHom.mem_ker.mp hx
    have hax : a x ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      change d x = 1
      rw [hmatch, hbx, map_one]
    obtain ⟨n, hn⟩ := hax
    have hxj : x.1 = j n := Subtype.ext (Prod.ext hn.symm hbx)
    have hn' : n = 1 := by
      rw [← hjapply n, ← hxj]
      exact x.property
    change x = 1
    apply Subtype.ext
    rw [hxj, hn']
    exact Subtype.ext (Prod.ext (S.inl.map_one) rfl)
  exact ⟨(MulEquiv.ofBijective a₀ ⟨ha₀_inj, ha₀_sur⟩).symm.trans
    (MulEquiv.ofBijective b₀ ⟨hb₀_inj, hb₀_sur⟩)⟩

/-- Equal factor sets on a subgroup suffice when raising to its index fixes the central kernel. -/
theorem mulEquiv_of_same_central_data_on_subgroup [Finite Q]
    (s : S.Section) (t : T.Section) (hs : s 1 = 1) (ht : t 1 = 1)
    (hsC : ∀ n e, Commute (S.inl n) e) (htC : ∀ n e, Commute (T.inl n) e)
    (P : Subgroup Q) (hp : ∀ n : N, n ^ P.index = n)
    (hFactors : ∀ q r : Q, q ∈ P → r ∈ P → s.factorSet q r = t.factorSet q r) :
    Nonempty (E ≃* E') := by
  refine mulEquiv_of_same_central_data_on_subgroup_of_pow_bijective s t hs ht hsC htC P ?_ hFactors
  constructor
  · intro x y h
    exact (hp x).symm.trans (h.trans (hp y))
  · intro n
    exact ⟨n, hp n⟩

end GroupExtension.Section

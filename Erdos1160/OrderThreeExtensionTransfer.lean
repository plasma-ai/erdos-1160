module

public import Erdos1160.GroupExtensionCount
public import Erdos1160.OrderThreeComparisonSubgroup
import Mathlib.GroupTheory.Transfer
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Comparing extensions by a group of order three

Transfer on the common action kernel compares two extensions whose factor
sets agree above a subgroup of index coprime to three. A comparison subgroup
of the full fiber product then gives the required isomorphism.
-/

@[expose] public section

namespace GroupExtension.Section

local notation "C₃" => Multiplicative (ZMod 3)

variable {E E' Q : Type*} [Group E] [Group E'] [Group Q]
variable {S : GroupExtension C₃ E Q} {T : GroupExtension C₃ E' Q}

private theorem kernelCoordinate_mul_of_trivial_action (s : S.Section)
    (ρ : Q →* MulAut C₃) (hρ : S.conjAct = ρ.comp S.rightHom)
    (x y : E) (hx : ρ (S.rightHom x) = 1) :
    s.kernelCoordinate (x * y) =
      s.kernelCoordinate x * s.kernelCoordinate y * s.factorSet (S.rightHom x) (S.rightHom y) := by
  obtain ⟨⟨n, q⟩, rfl⟩ := s.coordinateEquiv.surjective x
  obtain ⟨⟨m, r⟩, rfl⟩ := s.coordinateEquiv.surjective y
  have hx' := s.coordinateEquiv.symm_apply_apply (n, q)
  have hy' := s.coordinateEquiv.symm_apply_apply (m, r)
  change ρ (s.coordinateEquiv.symm (s.coordinateEquiv (n, q))).2 = 1 at hx
  rw [hx'] at hx
  have hact : S.conjAct (s q) = 1 := by
    rw [hρ, MonoidHom.comp_apply, rightHom_section]
    exact hx
  rw [← s.coordinateEquiv_mul]
  change (s.coordinateEquiv.symm _).1 = (s.coordinateEquiv.symm _).1 *
    (s.coordinateEquiv.symm _).1 * s.factorSet (s.coordinateEquiv.symm _).2 (s.coordinateEquiv.symm _).2
  rw [Equiv.symm_apply_apply, hx', hy', hact, MulAut.one_apply]

private theorem kernelCoordinate_inclusion (s : S.Section) (hs : s 1 = 1) (n : C₃) :
    s.kernelCoordinate (S.inl n) = n := by
  have h : s.coordinateEquiv (n, 1) = S.inl n := by
    change S.inl n * s 1 = S.inl n
    rw [hs, mul_one]
  change (s.coordinateEquiv.symm (S.inl n)).1 = n
  rw [← h, Equiv.symm_apply_apply]

private theorem power_square_index_c3 (k : ℕ) (hk : k.Coprime 3) (n : C₃) :
    n ^ (k * k) = n := by
  have hn : n ^ 3 = 1 :=
    (by decide +kernel : ∀ a : C₃, a ^ 3 = 1) n
  have hd := Nat.prime_three.coprime_iff_not_dvd.mp hk.symm
  have h0 : k % 3 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
  have hcases : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rw [pow_eq_pow_mod _ hn, Nat.mul_mod k k 3]
  rcases hcases with h | h
  · rw [h]
    exact pow_one n
  · rw [h]
    exact pow_one n

/-- Extensions with the same action and normalized factor data on a subgroup
of index coprime to three have isomorphic middle groups. -/
theorem mulEquiv_of_same_action_and_data_on_subgroup [Finite Q]
    (s : S.Section) (t : T.Section) (hs : s 1 = 1) (ht : t 1 = 1)
    (ρ : Q →* MulAut C₃) (hρS : S.conjAct = ρ.comp S.rightHom)
    (hρT : T.conjAct = ρ.comp T.rightHom)
    (P : Subgroup Q) (hP : P ≤ ρ.ker) (hindex : P.index.Coprime 3)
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
  let ψ := ρ.comp d
  let H := ψ.ker
  let L := (P.comap d).subgroupOf H
  have hle : P.comap d ≤ H := fun x hx => hP hx
  have hdvd : L.index ∣ P.index := by
    have h := Subgroup.relIndex_dvd_index_of_le hle
    rw [P.index_comap_of_surjective hd] at h
    exact h
  have hLindex : L.index.Coprime 3 := hindex.coprime_dvd_left hdvd
  let : L.FiniteIndex := ⟨fun h => by simp [h] at hLindex⟩
  let χ : L →* C₃ :=
    { toFun := fun x => s.kernelCoordinate (a (x : H)) / t.kernelCoordinate (b (x : H))
      map_one' := by
        change s.kernelCoordinate (a (1 : F)) / t.kernelCoordinate (b (1 : F)) = 1
        rw [map_one, map_one, ← S.inl.map_one, ← T.inl.map_one,
          kernelCoordinate_inclusion s hs, kernelCoordinate_inclusion t ht, div_one]
      map_mul' := by
        intro x y
        have hxS : ρ (S.rightHom (a (x : H))) = 1 := (x : H).property
        have hxT : ρ (T.rightHom (b (x : H))) = 1 := by
          rw [← hmatch]
          exact hxS
        change s.kernelCoordinate (a ((x : F) * (y : F))) /
          t.kernelCoordinate (b ((x : F) * (y : F))) = _
        rw [map_mul, map_mul, kernelCoordinate_mul_of_trivial_action s ρ hρS _ _ hxS,
          kernelCoordinate_mul_of_trivial_action t ρ hρT _ _ hxT]
        change _ * _ * s.factorSet (d (x : F)) (d (y : F)) / (_ * _ * t.factorSet _ _) = _
        have hxP : d (x : F) ∈ P := x.property
        have hyP : d (y : F) ∈ P := y.property
        rw [← hmatch (x : F), ← hmatch (y : F), hFactors _ _ hxP hyP,
          mul_div_mul_right_eq_div, mul_div_mul_comm] }
  let j : C₃ →* H :=
    { toFun := fun n => ⟨⟨(S.inl n, 1), by
          change S.rightHom (S.inl n) = T.rightHom 1
          simp⟩, by
          change ρ (S.rightHom (S.inl n)) = 1
          simp⟩
      map_one' := Subtype.ext (Subtype.ext (Prod.ext (S.inl.map_one) rfl))
      map_mul' n m := Subtype.ext (Subtype.ext (Prod.ext (S.inl.map_mul n m) (one_mul 1).symm)) }
  let j' : C₃ →* H :=
    { toFun := fun n => ⟨⟨(1, T.inl n), by
          change S.rightHom 1 = T.rightHom (T.inl n)
          simp⟩, by
          change ρ (S.rightHom 1) = 1
          simp⟩
      map_one' := Subtype.ext (Subtype.ext (Prod.ext rfl (T.inl.map_one)))
      map_mul' n m := Subtype.ext (Subtype.ext (Prod.ext (one_mul 1).symm (T.inl.map_mul n m))) }
  let J : Bool → C₃ →* H := fun side => if side then j' else j
  have hConjJ (f : F) (side : Bool) (n : C₃) :
      MulAut.conjNormal f (J side n) = J side (ψ f n) := by
    cases side
    · apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · change a f * S.inl n * (a f)⁻¹ = S.inl (ψ f n)
        rw [← S.inl_conjAct_comm, hρS]
        rfl
      · change b f * 1 * (b f)⁻¹ = 1
        rw [mul_one, mul_inv_cancel]
    · apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · change a f * 1 * (a f)⁻¹ = 1
        rw [mul_one, mul_inv_cancel]
      · change b f * T.inl n * (b f)⁻¹ = T.inl (ψ f n)
        rw [← T.inl_conjAct_comm, hρT]
        change T.inl (ρ (T.rightHom (b f)) n) = T.inl (ρ (d f) n)
        rw [hmatch]
  have hJmem (side : Bool) (n : C₃) : J side n ∈ L := by
    cases side
    · change S.rightHom (S.inl n) ∈ P
      simp
    · change S.rightHom 1 ∈ P
      simp
  have hχJ (side : Bool) (n : C₃) :
      χ ⟨J side n, hJmem side n⟩ = if side then n⁻¹ else n := by
    cases side
    · change s.kernelCoordinate (S.inl n) / t.kernelCoordinate 1 = n
      rw [← T.inl.map_one, kernelCoordinate_inclusion s hs,
        kernelCoordinate_inclusion t ht, div_one]
    · change s.kernelCoordinate 1 / t.kernelCoordinate (T.inl n) = n⁻¹
      rw [← S.inl.map_one, kernelCoordinate_inclusion s hs,
        kernelCoordinate_inclusion t ht, one_div]
  have hComm (side : Bool) (n : C₃) (g : H) : Commute (J side n) g := by
    apply Commute.symm
    apply mul_inv_eq_iff_eq_mul.mp
    have h := hConjJ (g : F) side n
    rw [show ψ (g : F) = 1 from g.property, MulAut.one_apply] at h
    apply Subtype.ext
    exact congrArg (fun x : H => (x : F)) h
  have hTrans (side : Bool) (n : C₃) :
      χ.transfer (J side n) = if side then (n ^ L.index)⁻¹ else n ^ L.index := by
    have key (k : ℕ) (f : H) (_ : f⁻¹ * (J side n) ^ k * f ∈ L) :
        f⁻¹ * (J side n) ^ k * f = (J side n) ^ k := by
      rw [← ((hComm side n f⁻¹).pow_left k).eq, mul_assoc, inv_mul_cancel, mul_one]
    rw [MonoidHom.transfer_eq_pow χ (J side n) key]
    calc
      _ = χ ⟨J side (n ^ L.index), hJmem side (n ^ L.index)⟩ :=
        congrArg χ (Subtype.ext ((J side).map_pow n L.index).symm)
      _ = _ := hχJ side (n ^ L.index)
  let η := χ.transfer ^ L.index
  have hη (side : Bool) (n : C₃) :
      η (J side n) = if side then n⁻¹ else n := by
    rw [MonoidHom.pow_apply, hTrans]
    cases side
    · change (n ^ L.index) ^ L.index = n
      rw [← pow_mul, power_square_index_c3 _ hLindex]
    · change ((n ^ L.index)⁻¹) ^ L.index = n⁻¹
      rw [inv_pow, ← pow_mul, power_square_index_c3 _ hLindex]
  obtain ⟨K, hK⟩ := Erdos1160.exists_comparison_subgroup_of_c3_action ψ η J hη hConjJ
  let a₀ := a.comp K.subtype
  let b₀ := b.comp K.subtype
  have ha₀_sur : Function.Surjective a₀ := by
    intro x
    obtain ⟨y, hy⟩ := T.rightHom_surjective (S.rightHom x)
    let f : F := ⟨(x, y), hy.symm⟩
    obtain ⟨n, hn⟩ := (hK true).2 f
    refine ⟨⟨_, hn⟩, ?_⟩
    change 1 * x = x
    rw [one_mul]
  have hb₀_sur : Function.Surjective b₀ := by
    intro y
    obtain ⟨x, hx⟩ := S.rightHom_surjective (T.rightHom y)
    let f : F := ⟨(x, y), hx⟩
    obtain ⟨n, hn⟩ := (hK false).2 f
    refine ⟨⟨_, hn⟩, ?_⟩
    change 1 * y = y
    rw [one_mul]
  have ha₀_inj : Function.Injective a₀ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hax : a x = 1 := MonoidHom.mem_ker.mp hx
    have hbx : b x ∈ T.inl.range := by
      rw [T.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← hmatch x]
      change S.rightHom (a x) = 1
      rw [hax, map_one]
    obtain ⟨n, hn⟩ := hbx
    have he : x.1 = (J true n : F) := Subtype.ext (Prod.ext hax hn.symm)
    have hn' : n = 1 := (hK true).1 n |>.mp (he ▸ x.property)
    change x = 1
    apply Subtype.ext
    rw [he, hn', map_one]
    rfl
  have hb₀_inj : Function.Injective b₀ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hbx : b x = 1 := MonoidHom.mem_ker.mp hx
    have hax : a x ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      change d x = 1
      rw [hmatch, hbx, map_one]
    obtain ⟨n, hn⟩ := hax
    have he : x.1 = (J false n : F) := Subtype.ext (Prod.ext hn.symm hbx)
    have hn' : n = 1 := (hK false).1 n |>.mp (he ▸ x.property)
    change x = 1
    apply Subtype.ext
    rw [he, hn', map_one]
    rfl
  exact ⟨(MulEquiv.ofBijective a₀ ⟨ha₀_inj, ha₀_sur⟩).symm.trans
    (MulEquiv.ofBijective b₀ ⟨hb₀_inj, hb₀_sur⟩)⟩

end GroupExtension.Section

/-- info: 'GroupExtension.Section.mulEquiv_of_same_action_and_data_on_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.Section.mulEquiv_of_same_action_and_data_on_subgroup

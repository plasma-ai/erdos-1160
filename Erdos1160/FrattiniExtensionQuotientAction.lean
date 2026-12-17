module

public import Erdos1160.FrattiniElementaryFourQuotientAction
public import Erdos1160.ElementaryFrattiniSixteenCommonLine

/-!
# Conjugation on an invariant quotient of a Frattini kernel

The descended group extension has the same marked quotient. The kernel
projection intertwines both quotient actions.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

theorem exists_frattiniExtension_quotientAction {N E Q V : Type}
    [CommGroup N] [Group E] [Finite E] [Group Q] [CommGroup V]
    (S : GroupExtension N E Q) (hE : IsPGroup 2 E) (hΦ : S.inl.range = frattini E)
    (π : N →* V) (hπ : Function.Surjective π)
    (hstable : ∀ (g : E) (z : N), π z = 1 → π (S.conjAct g z) = 1) :
    ∃ (P : FiniteGrp.{0}) (q : E →* P) (T : GroupExtension V P Q),
      Function.Surjective q ∧ IsPGroup 2 P ∧ T.inl.range = frattini P ∧
      (∀ z, T.inl (π z) = q (S.inl z)) ∧ (∀ x, T.rightHom (q x) = S.rightHom x) ∧
      ∀ a z, T.quotientActionOfCommKernel a (π z) = π (S.quotientActionOfCommKernel a z) := by
  classical
  let K := π.ker.map S.inl
  let : K.Normal := ⟨fun _ hx a => by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [← S.inl_conjAct_comm]
    exact mem_map_of_mem S.inl (MonoidHom.mem_ker.mpr (hstable a z (MonoidHom.mem_ker.mp hz)))⟩
  let q := QuotientGroup.mk' K
  let f := q.comp S.inl
  have hfker : f.ker = π.ker := by
    ext z
    rw [MonoidHom.mem_ker]
    change (S.inl z : E ⧸ K) = 1 ↔ z ∈ π.ker
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨w, hw, he⟩
      exact (S.inl_injective he) ▸ hw
    · exact mem_map_of_mem S.inl
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  let j := (QuotientGroup.lift π.ker f hfker.ge).comp e.symm.toMonoidHom
  have hj (z : N) : j (π z) = f z := by
    have h : e (QuotientGroup.mk z) = π z := rfl
    change QuotientGroup.lift π.ker f hfker.ge (e.symm (π z)) = _
    rw [← h, e.symm_apply_apply]
    rfl
  have hinj : Function.Injective j := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨z, rfl⟩ := hπ v
    rw [MonoidHom.mem_ker, hj] at hv
    have hz : z ∈ f.ker := hv
    rwa [hfker, MonoidHom.mem_ker, ← Subgroup.mem_bot] at hz
  have hK : K ≤ S.rightHom.ker := by
    rintro _ ⟨z, _, rfl⟩
    exact S.rightHom_inl z
  let r := QuotientGroup.lift K S.rightHom hK
  have hr (x : E) : r (q x) = S.rightHom x := rfl
  have hjr : j.range = r.ker := by
    ext u
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K u
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨z, rfl⟩ := hπ v
      rw [hj] at hv
      rw [MonoidHom.mem_ker, ← hv]
      exact S.rightHom_inl z
    · intro hx
      have hx' : x ∈ S.rightHom.ker := hx
      obtain ⟨z, rfl⟩ := S.range_inl_eq_ker_rightHom ▸ hx'
      exact ⟨π z, hj z⟩
  let T : GroupExtension V (E ⧸ K) Q :=
    ⟨j, r, hinj, hjr, fun a => by obtain ⟨x, hx⟩ := S.rightHom_surjective a; exact ⟨q x, hx⟩⟩
  have hjrange : j.range = f.range := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨z, rfl⟩ := hπ v
      exact ⟨z, (hj z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨π z, hj z⟩
  refine ⟨FiniteGrp.of (E ⧸ K), q, T, QuotientGroup.mk'_surjective K,
    hE.of_surjective q (QuotientGroup.mk'_surjective K), ?_, hj, hr, ?_⟩
  · change j.range = _
    rw [hjrange, MonoidHom.range_comp, hΦ]
    exact map_frattini_of_surjective_isPGroup_two hE q (QuotientGroup.mk'_surjective K)
  · intro a z
    change T.quotientActionOfCommKernel a (π z) = π (S.quotientActionOfCommKernel a z)
    obtain ⟨x, rfl⟩ := S.rightHom_surjective a
    have hS : S.quotientActionOfCommKernel (S.rightHom x) = S.conjAct x :=
      DFunLike.congr_fun S.conjAct_eq_quotientActionOfCommKernel_comp.symm x
    have hT : T.quotientActionOfCommKernel (S.rightHom x) = T.conjAct (q x) :=
      DFunLike.congr_fun T.conjAct_eq_quotientActionOfCommKernel_comp.symm (q x)
    rw [hS, hT]
    apply T.inl_injective
    rw [T.inl_conjAct_comm, show T.inl (π z) = q (S.inl z) from hj z,
      show T.inl (π (S.conjAct x z)) = q (S.inl (S.conjAct x z)) from hj _, S.inl_conjAct_comm,
      map_mul, map_mul, map_inv]

end Erdos1160

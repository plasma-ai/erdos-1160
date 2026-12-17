module

public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.FrattiniQuotientStructure
import all Erdos1160.FrattiniCoordinates

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem card_two_pow_rank_of_square_one {G : Type*} [Group G] [Finite G]
    (hs : ∀ x : G, x ^ 2 = 1) : Nat.card G = 2 ^ Group.rank G := by
  obtain ⟨d, ⟨e⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hs
  rw [(Group.rank_congr e).trans (rank_binary_coordinates d), Nat.card_congr e.toEquiv]
  change Nat.card (Fin d → ZMod 2) = _
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]

/-- Count displacements of generators trivial modulo the Frattini subgroup.
Generators chosen from the center have central displacements. -/
theorem card_frattini_kernel_le_central_generator_bound {L : Type*} [Group L] [Finite L]
    (hL : IsPGroup 2 L) :
    ∃ k j : ℕ, k + j = Group.rank L ∧
      Nat.card (center L) = Nat.card (frattini L ⊓ center L : Subgroup L) * 2 ^ k ∧
      Nat.card (frattiniQuotientMulAut L).ker ≤
        Nat.card (frattini L ⊓ center L : Subgroup L) ^ k * Nat.card (frattini L) ^ j := by
  classical
  let N := frattini L
  let Z := center L
  let C := N ⊓ Z
  let Q := L ⧸ N
  let π := QuotientGroup.mk' N
  let A := Z.map π
  let : A.Normal := Subgroup.Normal.map (H := Z) inferInstance π (QuotientGroup.mk'_surjective N)
  let R := Q ⧸ A
  let p := QuotientGroup.mk' A
  have hsQ (q : Q) : q ^ 2 = 1 := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (sq_mem_frattini_of_isPGroup_two hL x)
  have hA : Nat.card A = 2 ^ Group.rank A := card_two_pow_rank_of_square_one fun x =>
    Subtype.ext (hsQ x.val)
  have hR : Nat.card R = 2 ^ Group.rank R := card_two_pow_rank_of_square_one fun x => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective A x
    rw [← map_pow, hsQ, map_one]
  have hd : Group.rank A + Group.rank R = Group.rank L := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    change 2 ^ (Group.rank A + Group.rank R) = 2 ^ Group.rank L
    rw [pow_add, ← hA, ← hR, ← card_frattini_quotient_two_pow_rank hL]
    exact (A.card_eq_card_quotient_mul_card_subgroup.trans (Nat.mul_comm _ _)).symm
  let c := π.comp Z.subtype
  have hker : Nat.card c.ker = Nat.card C := by
    refine Nat.card_congr { toFun := fun x => ⟨x.val.val, ?_, x.val.property⟩,
                            invFun := fun x => ⟨⟨x.val, x.property.2⟩, ?_⟩,
                            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    · exact (QuotientGroup.eq_one_iff _).mp x.property
    · exact (QuotientGroup.eq_one_iff _).mpr x.property.1
  have hrange : c.range = A := by rw [MonoidHom.range_comp, range_subtype]
  have hcenter := Subgroup.card_ker_mul_card_range c
  rw [hker, hrange, hA] at hcenter
  refine ⟨Group.rank A, Group.rank R, hd, hcenter.symm, ?_⟩
  obtain ⟨S, hS, hSgen⟩ := Group.rank_spec A
  obtain ⟨T, hT, hTgen⟩ := Group.rank_spec R
  have hSL (s : S) : ∃ z : Z, π z = (s.val : Q) := by
    obtain ⟨z, hz, he⟩ := s.val.property
    exact ⟨⟨z, hz⟩, he⟩
  choose z hz using hSL
  choose y hy using fun t : T => ((QuotientGroup.mk'_surjective A).comp
    (QuotientGroup.mk'_surjective N)) (t.val : R)
  let K := (frattiniQuotientMulAut L).ker
  have hfix (a : K) (x : L) : (a.val x / x) ∈ N := by
    apply QuotientGroup.eq_iff_div_mem.mp
    exact DFunLike.congr_fun (MonoidHom.mem_ker.mp a.property) (QuotientGroup.mk x)
  let code (a : K) : (S → C) × (T → N) :=
    (fun s => ⟨a.val (z s) / z s, hfix a _, Z.div_mem
      (Subgroup.map_center_le_center a.val.surjective ⟨z s, (z s).property, rfl⟩) (z s).property⟩,
     fun t => ⟨a.val (y t) / y t, hfix a _⟩)
  have hinj : Function.Injective code := by
    intro a b hab
    let D := a.val.toMonoidHom.eqLocus b.val.toMonoidHom
    have hzD (s : S) : (z s : L) ∈ D := by
      have h := congrArg (fun w : (S → C) × (T → N) => (w.1 s : L)) hab
      exact div_left_inj.mp h
    have hyD (t : T) : y t ∈ D := by
      have h := congrArg (fun w : (S → C) × (T → N) => (w.2 t : L)) hab
      exact div_left_inj.mp h
    let B := D.map π
    have hAB : A ≤ B := by
      intro x hx
      have hh : B.comap A.subtype = ⊤ := by
        apply top_unique
        rw [← hSgen, Subgroup.closure_le]
        intro s hs
        exact ⟨z ⟨s, hs⟩, hzD _, hz _⟩
      exact show (⟨x, hx⟩ : A) ∈ B.comap A.subtype from hh ▸ mem_top _
    have hBmap : B.map p = ⊤ := by
      apply top_unique
      rw [← hTgen, Subgroup.closure_le]
      intro t ht
      let i : T := ⟨t, ht⟩
      exact ⟨π (y i), ⟨y i, hyD i, rfl⟩, hy i⟩
    have hB : B = ⊤ := by
      have hker : p.ker ≤ B := by simpa only [p, QuotientGroup.ker_mk'] using hAB
      rw [← Subgroup.comap_map_eq_self hker, hBmap, Subgroup.comap_top]
    have hD : D = ⊤ := by
      apply frattini_nongenerating
      rw [sup_comm, ← QuotientGroup.comap_map_mk', show D.map π = ⊤ from hB, Subgroup.comap_top]
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    exact show x ∈ D from hD ▸ mem_top _
  have hcS : Nat.card S = Group.rank A := by simpa [Nat.card_eq_fintype_card] using hS
  have hcT : Nat.card T = Group.rank R := by simpa [Nat.card_eq_fintype_card] using hT
  exact (Nat.card_le_card_of_injective code hinj).trans_eq (by rw [Nat.card_prod, Nat.card_fun,
    Nat.card_fun, hcS, hcT])

end Erdos1160

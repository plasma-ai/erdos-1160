module

public import Erdos1160.FiniteModuleSummandCensus
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace Erdos1160

/-- Number of subsets with size at most `d` in a set of size `N`. -/
def summandSubsetCount (N d : ℕ) : ℕ := ∑ k ∈ Finset.range (d + 1), N.choose k

private theorem one_le_subsetCount (N d : ℕ) : 1 ≤ summandSubsetCount N d := by
  unfold summandSubsetCount
  exact (Nat.choose_zero_right N).symm.le.trans
    (Finset.single_le_sum (f := N.choose) (fun _ _ => Nat.zero_le _) (by simp))

theorem summandSubsetCount_succ_succ (N d : ℕ) :
    summandSubsetCount (N+1) (d+1) = summandSubsetCount N (d+1) + summandSubsetCount N d := by
  unfold summandSubsetCount
  rw [Finset.sum_range_succ' (Nat.choose (N+1)), Finset.sum_range_succ' (Nat.choose N) (d+1)]
  simp only [Nat.choose_succ_succ', Finset.sum_add_distrib, Nat.choose_zero_right]
  omega

theorem summandSubsetCount_le_pow (N d : ℕ) : summandSubsetCount N d ≤ (N+1)^d := by
  induction N generalizing d with
  | zero =>
    cases d with
    | zero => simp [summandSubsetCount]
    | succ d =>
      unfold summandSubsetCount
      rw [Finset.sum_range_succ' (Nat.choose 0)]
      simp
  | succ N ih =>
    cases d with
    | zero => simp [summandSubsetCount]
    | succ d =>
      rw [summandSubsetCount_succ_succ]
      calc
        _ ≤ (N+1)^(d+1) + (N+1)^d := Nat.add_le_add (ih _) (ih _)
        _ = (N+1)^d * (N+1+1) := by rw [pow_succ]; ring
        _ ≤ (N+1+1)^(d+1) := by
          rw [pow_succ]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

variable {R : Type} [Ring R]

private theorem trivial_cover (M : ModuleCat.{0} R) [Finite M] (N d : ℕ)
    (ht : ∀ (X : ModuleCat.{0} R), LinearRetract R X M → Nat.card X ≤ 2^d → Subsingleton X) :
    ∃ S : Finset (ModuleCat.{0} R), S.card ≤ summandSubsetCount N d ∧
      ∀ X : ModuleCat.{0} R, LinearRetract R X M → Nat.card X ≤ 2^d →
        ∃ T ∈ S, Nonempty (X ≃ₗ[R] T) := by
  classical
  let T := ModuleCat.of R (⊥ : Submodule R M)
  refine ⟨{T}, by simpa only [Finset.card_singleton] using one_le_subsetCount N d, ?_⟩
  intro X hx hs
  let : Subsingleton X := ht X hx hs
  let : Subsingleton T := inferInstanceAs (Subsingleton (⊥ : Submodule R M))
  exact ⟨T, Finset.mem_singleton_self _, ⟨LinearEquiv.ofSubsingleton X T⟩⟩

/-- A cover by isomorphism classes respecting the sizes of both the ambient module and the summand. -/
theorem exists_sized_linear_summand_cover (N d : ℕ) (M : ModuleCat.{0} R) [Finite M]
    (hM : Nat.card M ≤ 2^N) :
    ∃ S : Finset (ModuleCat.{0} R), S.card ≤ summandSubsetCount N d ∧
      ∀ X : ModuleCat.{0} R, LinearRetract R X M → Nat.card X ≤ 2^d →
        ∃ T ∈ S, Nonempty (X ≃ₗ[R] T) := by
  classical
  induction N generalizing d M with
  | zero =>
    apply trivial_cover
    intro X hx _
    let : Subsingleton M := Finite.card_le_one_iff_subsingleton.mp (by simpa using hM)
    obtain ⟨i,r,hr⟩ := hx
    exact ⟨fun a b => hr.injective (Subsingleton.elim (i a) (i b))⟩
  | succ N ih =>
    by_cases hm : 1 < Nat.card M
    · cases d with
      | zero =>
        apply trivial_cover
        intro X hx hs
        let : Finite X := hx.finite_source
        exact Finite.card_le_one_iff_subsingleton.mp (by simpa using hs)
      | succ d =>
        obtain ⟨U,V,hU,hu,hv,⟨e⟩,hloc⟩ := LinearRetract.exists_local_factor M hm
        let : Finite U := hu
        let : Finite V := hv
        have hprod := (Nat.card_congr e.toEquiv).trans_le hM
        rw [Nat.card_prod, pow_succ] at hprod
        have hun := (Nat.mul_le_mul_right (Nat.card V) hU).trans hprod
        have hvn : Nat.card V ≤ 2^N := by omega
        obtain ⟨S,hs,hS⟩ := ih (d+1) V hvn
        obtain ⟨T,ht,hT⟩ := ih d V hvn
        let addU (K : ModuleCat.{0} R) := ModuleCat.of R (U × K)
        refine ⟨S ∪ T.image addU, ?_, ?_⟩
        · rw [summandSubsetCount_succ_succ]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs (Finset.card_image_le.trans ht))
        · intro X hx hxsize
          obtain ⟨i,r,hr⟩ := hx
          let f := e.trans (LinearRetract.prodKerEquiv i r hr).symm
          rcases LinearRetract.exchange f hloc with h | ⟨K,hK,⟨ek⟩⟩
          · obtain ⟨Q,hq,he⟩ := hS X h hxsize
            exact ⟨Q, Finset.mem_union_left _ hq, he⟩
          · have hkprod := (Nat.card_congr ek.symm.toEquiv).trans_le hxsize
            rw [Nat.card_prod, pow_succ] at hkprod
            have hk2 := (Nat.mul_le_mul_right (Nat.card K) hU).trans hkprod
            obtain ⟨Q,hq,⟨eqK⟩⟩ := hT K hK (by omega)
            exact ⟨addU Q, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq),
              ⟨ek.trans ((LinearEquiv.refl R U).prodCongr eqK)⟩⟩
    · apply trivial_cover
      intro X hx _
      let : Subsingleton M := Finite.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨i,r,hr⟩ := hx
      exact ⟨fun a b => hr.injective (Subsingleton.elim (i a) (i b))⟩

theorem card_sized_pairwise_nonisomorphic_linear_retracts_le {I : Type*} (N d : ℕ)
    (M : ModuleCat.{0} R) [Finite M] (hM : Nat.card M ≤ 2^N)
    (X : I → ModuleCat.{0} R) (hs : ∀ i, LinearRetract R (X i) M)
    (hx : ∀ i, Nat.card (X i) ≤ 2^d) (hd : ∀ i j, Nonempty (X i ≃ₗ[R] X j) → i = j) :
    Nat.card I ≤ summandSubsetCount N d := by
  classical
  obtain ⟨S,hsz,hS⟩ := exists_sized_linear_summand_cover N d M hM
  choose T hT he using fun i => hS (X i) (hs i) (hx i)
  let f (i : I) : S := ⟨T i,hT i⟩
  have hf : Function.Injective f := by
    intro i j h
    have heq : T i = T j := congrArg Subtype.val h
    exact hd i j ⟨(he i).some.trans ((heq ▸ (he j).some.symm) : T i ≃ₗ[R] X j)⟩
  exact (Nat.card_le_card_of_injective f hf).trans (by simpa using hsz)

end Erdos1160

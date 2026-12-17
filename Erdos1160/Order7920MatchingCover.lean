module

public import Erdos1160.Order7920MatchingCount

@[expose] public section

open Equiv

namespace Erdos1160.Order7920

theorem exists_matching_code (t : FreeMatching Points) (s : Bool)
    (hs : ∀ (r : ZMod 5) x, t.val (move r x) = move ((if s then 1 else -1) * r) (t.val x)) :
    ∃ c : Code, ∀ x, value c x = t.val x := by
  classical
  let a : ZMod 5 := if s then 1 else -1
  have ha : a ≠ 0 := by cases s <;> decide
  have hleft (x : Fin 4) : ∃ y : Fin 4, t.val (.inl x) = .inl y := by
    rcases he : t.val (.inl x) with y | ⟨j,b⟩
    · exact ⟨_,rfl⟩
    · have h := hs 1 (.inl x)
      change t.val (.inl x) = move (a*1) (t.val (.inl x)) at h
      rw [he,mul_one] at h
      have hb : b = b + a := congrArg Prod.snd (Sum.inr.inj h)
      exact (ha (add_left_cancel (a := b) (by simpa only [add_zero] using hb.symm))).elim
  have hright (i : Fin 28) : ∃ (j : Fin 28) (b : ZMod 5), t.val (.inr (i,0)) = .inr (j,b) := by
    rcases he : t.val (.inr (i,0)) with y | ⟨j,b⟩
    · have h := hs 1 (.inr (i,0))
      change t.val (.inr (i,0+1)) = move (a*1) (t.val (.inr (i,0))) at h
      rw [he,zero_add] at h
      have hh := t.val.injective (h.trans he.symm)
      exact ((by decide : (1 : ZMod 5) ≠ 0) (congrArg Prod.snd (Sum.inr.inj hh))).elim
    · exact ⟨j,b,rfl⟩
  choose l hl using hleft
  choose j w hj using hright
  have hblock (i : Fin 28) (b : ZMod 5) : t.val (.inr (i,b)) = .inr (j i,w i+a*b) := by
    have h := hs b (.inr (i,0))
    change t.val (.inr (i,0+b)) = move (a*b) (t.val (.inr (i,0))) at h
    rw [hj,zero_add] at h
    exact h
  have hll (x) : l (l x) = x := by
    have h := square t (.inl x)
    rw [hl,hl] at h
    exact Sum.inl.inj h
  have hjj (i) : (j (j i), w (j i) + a*w i) = (i,0) := by
    have h := square t (.inr (i,0))
    rw [hj,hblock] at h
    exact Sum.inr.inj h
  let v : Perm (Fin 4) := ⟨l,l,hll,hll⟩
  let u : Perm (Fin 28) := ⟨j,j,fun i => congrArg Prod.fst (hjj i),fun i => congrArg Prod.fst (hjj i)⟩
  let V : FreeMatching (Fin 4) := ⟨v,by apply Equiv.ext; intro i; exact hll i,fun i h =>
    t.property.2 (.inl i) ((hl i).trans (congrArg Sum.inl h))⟩
  have hjne (i) : j i ≠ i := by
    intro he
    have hh := congrArg Prod.snd (hjj i)
    change w (j i)+a*w i = 0 at hh
    rw [he] at hh
    have hfix : ∃ b : ZMod 5, w i + a*b = b := by
      have test : ∀ (s : Bool) (w : ZMod 5), w+(if s then 1 else -1)*w=0 →
          ∃ b : ZMod 5, w+(if s then 1 else -1)*b=b := by decide +kernel
      exact test s _ hh
    obtain ⟨b,hb⟩ := hfix
    exact t.property.2 (.inr (i,b)) (by rw [hblock,he,hb])
  let U : FreeMatching (Fin 28) := ⟨u,by apply Equiv.ext; intro i; exact congrArg Prod.fst (hjj i),hjne⟩
  let c : Code := (V,s,⟨U,fun i => w i.val⟩)
  refine ⟨c,?_⟩
  rintro (x | ⟨i,b⟩)
  · exact (hl x).symm
  · rw [hblock]
    by_cases hi : i < j i
    · simp [value,c,U,u,hi,a]
    · have hh := congrArg Prod.snd (hjj i)
      change w (j i)+a*w i=0 at hh
      have ht : a*(b-w (j i))=w i+a*b := by
        have test : ∀ (s : Bool) (x y b : ZMod 5),
            y+(if s then 1 else -1)*x=0 → (if s then 1 else -1)*(b-y)=x+(if s then 1 else -1)*b := by decide +kernel
        exact test s (w i) (w (j i)) b hh
      simp [value,c,U,u,hi,a] at ht ⊢
      exact ht

end Erdos1160.Order7920

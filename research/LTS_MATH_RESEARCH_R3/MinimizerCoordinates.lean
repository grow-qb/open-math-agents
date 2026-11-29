import MinimizerAverage

namespace LTS142.Minimizers
open Finset
def AP (N : ℕ) (S : Finset ℕ) := (S ×ˢ Icc 1 N).filter (fun w => w.1+w.2∈S ∧ w.1+2*w.2∈S)

theorem ap_mem {N : ℕ} {S : Finset ℕ} {x d : ℕ} :
    (x,d)∈AP N S ↔ x∈S ∧ (1≤d ∧ d≤N) ∧ x+d∈S ∧ x+2*d∈S := by
  simp [AP,and_assoc]

variable {N : ℕ} {S : Finset ℕ}
def start (j : AP N S) : S := ⟨j.val.1,(ap_mem.mp j.prop).1⟩
def mid (j : AP N S) : S := ⟨j.val.1+j.val.2,(ap_mem.mp j.prop).2.2.1⟩
def last (j : AP N S) : S := ⟨j.val.1+2*j.val.2,(ap_mem.mp j.prop).2.2.2⟩
def edge (j : AP N S) : Finset S := {start j,mid j,last j}

theorem prod_edge (j : AP N S) (f : S → ℝ) :
    (∏ i∈edge j, f i)=f (start j)*f (mid j)*f (last j) := by
  rcases j with ⟨⟨x,d⟩,hj⟩
  have hd : 0<d := (ap_mem.mp hj).2.1.1
  let j : AP N S := ⟨(x,d),hj⟩
  have ne₁ : start j ≠ mid j := by intro he; have h:=congrArg Subtype.val he; change x=x+d at h; omega
  have ne₂ : start j ≠ last j := by intro he; have h:=congrArg Subtype.val he; change x=x+2*d at h; omega
  have ne₃ : mid j ≠ last j := by intro he; have h:=congrArg Subtype.val he; change x+d=x+2*d at h; omega
  change (∏ i∈edge j, f i)=f (start j)*f (mid j)*f (last j)
  simp [edge,ne₁,ne₂,ne₃,mul_assoc]

def keep (ω : S → Bool) : Finset ℕ := (univ.filter (fun i : S => ω i=true)).image Subtype.val

theorem keep_sub (ω : S → Bool) : keep ω ⊆ S := by
  intro x hx; obtain ⟨i,_,rfl⟩:=mem_image.mp hx; exact i.prop

theorem keep_mem (ω : S → Bool) (i : S) : i.val∈keep ω ↔ ω i=true := by
  simp [keep]

theorem pop_keep (ω : S → Bool) : population (fun i => bit (ω i))=((keep ω).card:ℝ) := by
  rw [keep,card_image_of_injective _ Subtype.val_injective,card_filter]
  simp [population,bit]

theorem edge_keep (ω : S → Bool) :
    edges (univ : Finset (AP N S)) edge (fun i => bit (ω i))=((AP N (keep ω)).card:ℝ) := by
  classical
  let Q (j : AP N S) := ω (start j)=true ∧ ω (mid j)=true ∧ ω (last j)=true
  let V := univ.filter Q
  have eq : V.image Subtype.val=AP N (keep ω) := by
    ext ⟨x,d⟩; constructor
    · intro h; obtain ⟨j,hj,he⟩:=mem_image.mp h; obtain ⟨hs,hm,hl⟩:= (mem_filter.mp hj).2
      rw [←he]
      exact ap_mem.mpr ⟨(keep_mem ω (start j)).2 hs,(ap_mem.mp j.prop).2.1,
        (keep_mem ω (mid j)).2 hm,(keep_mem ω (last j)).2 hl⟩
    · intro h; obtain ⟨hx,hd,hm,hl⟩ := ap_mem.mp h
      let j : AP N S := ⟨(x,d),ap_mem.mpr ⟨keep_sub ω hx,hd,keep_sub ω hm,keep_sub ω hl⟩⟩
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(keep_mem ω (start j)).1 hx,
        (keep_mem ω (mid j)).1 hm,(keep_mem ω (last j)).1 hl⟩,rfl⟩
  rw [←eq,card_image_of_injective _ Subtype.val_injective]
  simp only [V,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,edges,prod_edge]
  apply sum_congr rfl; intro j _
  by_cases h₁ : ω (start j)=true <;> by_cases h₂ : ω (mid j)=true <;> by_cases h₃ : ω (last j)=true <;> simp [bit,Q,h₁,h₂,h₃]

theorem minimal_weights {A : Finset ℕ} (hs : S⊆A)
    (H : ∀ T ⊆ A, T.Nonempty → (S.card+(AP N S).card)*T.card^3≤(T.card+(AP N T).card)*S.card^3)
    (w : S → ℝ) (hw : ∀ i, 0≤w i ∧ w i≤1) :
    ((S.card:ℝ)+(AP N S).card)*(population w)^3≤(S.card:ℝ)^3*(population w+edges univ (@edge N S) w) := by
  apply weighted_minimality _ _ (by positivity) (by positivity) _ w hw
  intro ω; rw [pop_keep,edge_keep]
  by_cases ne : (keep ω).Nonempty
  · exact_mod_cast (by simpa [mul_comm] using H (keep ω) (Subset.trans (keep_sub ω) hs) ne :
      (S.card+(AP N S).card)*(keep ω).card^3≤S.card^3*((keep ω).card+(AP N (keep ω)).card))
  · rw [not_nonempty_iff_eq_empty.mp ne]; simp [AP]
end LTS142.Minimizers

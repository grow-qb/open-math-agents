import SyndeticCharts
namespace LTS142.Charts
open Finset LTS142.Gap LTS142.Rulers

def mixedFree (B : Fin 4 → Finset ℕ) := ∀ (j : Fin 4 → Fin 4) (u : Fin 4 → ℕ), j 0≠j 1 →
    (∀ k, u k∈B (j k)) →
    ((j 0).val+4*u 0)+((j 2).val+4*u 2)=2*((j 1).val+4*u 1) →
    ((j 1).val+4*u 1)+((j 3).val+4*u 3)=2*((j 2).val+4*u 2) → False

def combine (B : Fin 4 → Finset ℕ) :=
    (univ.sigma B).image (fun w => w.1.val+4*w.2+1)

theorem combine_card (B : Fin 4 → Finset ℕ) : (combine B).card=∑ j, (B j).card := by
  rw [combine,card_image_of_injective,card_sigma]
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  change i.val+4*u+1=j.val+4*v+1 at h
  have e : i=j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  subst j; have q : u=v := by omega
  subst v; rfl

theorem mixed_of_free {M : ℕ} {A : Finset ℕ} (hf : (A:Set ℕ).IsAPOfLengthFree 4) :
    mixedFree (fun j => band A 4 M j) := by
  intro j u different inside e₁ e₂
  let x (i : Fin 4) := (j i).val+4*u i+1
  have inA (i : Fin 4) : x i∈A := by
    have h := (mem_filter.mp (inside i)).2
    simpa [x,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
  have a : x 0+x 2=2*x 1 := by dsimp [x]; omega
  have b : x 1+x 3=2*x 2 := by dsimp [x]; omega
  have ne : x 0≠x 1 := by
    intro eq; apply different; apply Fin.ext
    have := (j 0).isLt; have := (j 1).isLt; dsimp [x] at eq; omega
  let free := (Erdos142Ambient.official_free_iff A 4 (by decide)).mp hf
  rcases lt_or_gt_of_ne ne with h|h
  · apply free (x 0) (x 1-x 0) (by omega)
    intro i hi; interval_cases i
    · simpa using inA 0
    · rw [show x 0+1*(x 1-x 0)=x 1 by omega]; exact inA 1
    · rw [show x 0+2*(x 1-x 0)=x 2 by omega]; exact inA 2
    · rw [show x 0+3*(x 1-x 0)=x 3 by omega]; exact inA 3
  · apply free (x 3) (x 2-x 3) (by omega)
    intro i hi; interval_cases i
    · simpa using inA 3
    · rw [show x 3+1*(x 2-x 3)=x 2 by omega]; exact inA 2
    · rw [show x 3+2*(x 2-x 3)=x 1 by omega]; exact inA 1
    · rw [show x 3+3*(x 2-x 3)=x 0 by omega]; exact inA 0

theorem combine_free (B : Fin 4 → Finset ℕ) (mixed : mixedFree B)
    (rows : ∀ j, ∀ u d : ℕ, 0<d → ¬∀ k<4, u+k*d∈B j) :
    (combine B:Set ℕ).IsAPOfLengthFree 4 := by
  apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mpr
  intro a d hd all
  have pick (i : Fin 4) : ∃ j : Fin 4, ∃ u∈B j, j.val+4*u+1=a+i.val*d := by
    obtain ⟨⟨j,u⟩,hin,eq⟩:=mem_image.mp (all i.val i.isLt)
    exact ⟨j,u,(mem_sigma.mp hin).2,eq⟩
  choose j u inside eq using pick
  have e₀:=eq 0; have e₁:=eq 1; have e₂:=eq 2; have e₃:=eq 3
  change (j 0).val+4*u 0+1=a+0*d at e₀
  change (j 1).val+4*u 1+1=a+1*d at e₁
  change (j 2).val+4*u 2+1=a+2*d at e₂
  change (j 3).val+4*u 3+1=a+3*d at e₃
  by_cases same : j 0=j 1
  · have r₀ := (j 0).isLt; have r₁ := (j 1).isLt; have r₂ := (j 2).isLt; have r₃ := (j 3).isLt
    have s := congrArg Fin.val same
    have s₂ : j 2=j 0 := Fin.ext (by omega)
    have s₃ : j 3=j 0 := Fin.ext (by omega)
    apply rows (j 0) (u 0) (u 1-u 0) (by omega)
    intro k hk; interval_cases k
    · simpa using inside 0
    · rw [show u 0+1*(u 1-u 0)=u 1 by omega,same]; exact inside 1
    · rw [show u 0+2*(u 1-u 0)=u 2 by omega,←s₂]; exact inside 2
    · rw [show u 0+3*(u 1-u 0)=u 3 by omega,←s₃]; exact inside 3
  · exact mixed j u same inside (by omega) (by omega)

theorem combine_sub {M : ℕ} {B : Fin 4 → Finset ℕ} (inrange : ∀ j, B j⊆range M) : combine B⊆Icc 1 (4*M) := by
  intro x hx; obtain ⟨⟨j,u⟩,hin,rfl⟩:=mem_image.mp hx
  have ub := mem_range.mp (inrange j (mem_sigma.mp hin).2)
  change u<M at ub
  have jh := j.isLt; change j.val+4*u+1∈Icc 1 (4*M); exact mem_Icc.mpr ⟨by omega,by omega⟩
end LTS142.Charts

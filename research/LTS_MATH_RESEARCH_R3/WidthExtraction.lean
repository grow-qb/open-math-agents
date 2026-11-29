import MidpointEntropy
import LifetimeScale

namespace LTS142.Entropy
open Finset Real LTS142.Rulers

/-- A bounded integer-valued midpoint model. Only separation of distinct
points and forward midpoint preservation enter the extraction theorem. -/
def BoxModel {I : Type*} (A : Finset ℕ) (Q : ℕ) (f : ℕ → I → ℕ) :=
  Set.InjOn f (A:Set ℕ) ∧ (∀ x∈A, ∀ i, f x i≤Q) ∧
    ∀ x∈A, ∀ d : ℕ, 0<d → d≤x → x-d∈A → x+d∈A →
      ∀ i, f (x-d) i+f (x+d) i=2*f x i

theorem model_separates {I : Type*} {A : Finset ℕ} {Q : ℕ} {f : ℕ → I → ℕ} (hf : BoxModel A Q f) :
    Separates A (Q:ℝ) := by
  classical
  intro x hx d hd hd' ha hb
  have ne : f (x-d)≠f (x+d) := fun e => (show x-d≠x+d by omega) (hf.1 ha hb e)
  have hi : ∃ i, f (x-d) i≠f (x+d) i := by by_contra! h; exact ne (funext h)
  obtain ⟨i,hi⟩ := hi
  let F (v : ℕ) : ℝ := f v i
  have affine : MidpointAffine A F := by
    intro y hy e he he' hc hl; dsimp [F]; exact_mod_cast hf.2.2 y hy e he he' hc hl i
  have bounds (v : ℕ) (hv : v∈A) : 0≤F v ∧ F v≤Q := ⟨Nat.cast_nonneg _,by
    dsimp [F]; exact_mod_cast hf.2.1 v hv i⟩
  have mid := hf.2.2 x hx d hd hd' ha hb i
  rcases lt_or_gt_of_ne hi with pos|neg
  · refine ⟨F,affine,bounds,?_⟩
    have diff : f (x-d) i+2≤f (x+d) i := by omega
    have h : F (x-d)+2≤F (x+d) := by dsimp [F]; exact_mod_cast diff
    linarith
  · refine ⟨fun v => (Q:ℝ)-F v,?_,?_,?_⟩
    · intro y hy e he he' hc hl; dsimp; linarith only [affine y hy e he he' hc hl]
    · intro v hv; have := bounds v hv; constructor <;> linarith
    · have diff : f (x+d) i+2≤f (x-d) i := by omega
      have h : F (x+d)+2≤F (x-d) := by dsimp [F]; exact_mod_cast diff
      linarith

/-- Every level of the integer part of the least lifetime is three-free. -/
theorem lifetime_bucket_free (A : Finset ℕ) (j : ℕ) :
    ((A.filter (fun x => ⌊lifetime A x⌋₊=j):Finset ℕ):Set ℕ).IsAPOfLengthFree (3:ℕ) := by
  classical
  apply (Erdos142Ambient.official_free_iff _ 3 (by decide)).mpr
  intro a d hd hall
  have ha : a∈A ∧ ⌊lifetime A a⌋₊=j := by simpa using hall 0 (by decide)
  have hb : a+d∈A ∧ ⌊lifetime A (a+d)⌋₊=j := by simpa using hall 1 (by decide)
  have hc : a+2*d∈A ∧ ⌊lifetime A (a+2*d)⌋₊=j := by simpa using hall 2 (by decide)
  have adm := lifetime_admissible A
  have eq : a+d-d=a := by omega
  have eq' : a+d+d=a+2*d := by omega
  have edge := adm.2 (a+d) hb.1 d hd (by omega) (by rw [eq]; exact ha.1) (by rw [eq']; exact hc.1)
  rw [eq,eq'] at edge
  have lo := Nat.floor_le (adm.1 a ha.1)
  have hi := Nat.lt_floor_add_one (lifetime A (a+d))
  have lo' := Nat.floor_le (adm.1 _ hc.1)
  rw [ha.2] at lo; rw [hb.2] at hi; rw [hc.2] at lo'
  linarith

theorem bounded_observable_extraction {A : Finset ℕ} {Q : ℝ} (hQ : 1≤Q) (sep : Separates A Q) :
    ∃ B⊆A, (B:Set ℕ).IsAPOfLengthFree (3:ℕ) ∧
      A.card≤(⌊4*Q^2*Real.log (A.card:ℝ)⌋₊+1)*B.card := by
  classical
  rcases A.eq_empty_or_nonempty with rfl|hne
  · exact ⟨∅,Subset.rfl,by simpa using lifetime_bucket_free ∅ 0,by simp⟩
  let l (x : ℕ) := ⌊lifetime A x⌋₊
  let S := A.image l
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image (fun b => (A.filter (fun x => l x=b)).card) (hne.image l)
  let B := A.filter (fun x => l x=j)
  have bound := card_le_mul_card_image (f:=l) A B.card (fun b hb => hmax b hb)
  have sub : S⊆range (⌊4*Q^2*Real.log (A.card:ℝ)⌋₊+1) := by
    intro b hb; obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (entropy_lifetime hQ sep x hx)))
  have sz := card_le_card sub
  rw [card_range] at sz
  refine ⟨B,filter_subset _ _,lifetime_bucket_free A j,?_⟩
  change A.card≤B.card*S.card at bound
  exact bound.trans (by rw [Nat.mul_comm B.card]; exact Nat.mul_le_mul_right B.card sz)

/-- Even at half of the true extremal size there are robust lower
bounds on the alphabet width of every forward midpoint model, in any dimension. -/
theorem robust_width {N : ℕ} (hN : 0<N) :
    ∃ Z⊆Icc 1 (4*N), (Z:Set ℕ).IsAPOfLengthFree (4:ℕ) ∧
      Set.IsAPOfLengthFree.maxCard 4 (4*N)≤2*Z.card ∧
      ∀ q : ℕ, 64*radius N*(q+1)≤N → ∀ F : Finset ℕ, F.card≤q →
      ∀ Q : ℝ, 1≤Q → Separates (Z\F) Q →
        (N:ℝ)^2≤4194304*(radius N:ℝ)^3*((q:ℝ)+1)^2*Q^2*Real.log ((Z\F).card:ℝ) := by
  obtain ⟨Z,hZ,hf,hm,hb⟩ := half_max_mean hN
  refine ⟨Z,hZ,hf,hm,?_⟩
  intro q hq F hF Q hQ hs
  have h := hb q hq F hF
  have heu := mul_le_mul_of_nonneg_left (entropy_mean hQ hs)
    (show 0≤1048576*(radius N:ℝ)^3*((q:ℝ)+1)^2 by positivity)
  nlinarith only [h,heu]

end LTS142.Entropy

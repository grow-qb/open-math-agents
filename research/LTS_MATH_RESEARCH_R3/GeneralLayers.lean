import RadiusPacking
import SquarePaletteBound

namespace LTS142.Rulers
open Finset

/-- Positive-step interval progressions after translating to integers. -/
def PositiveFree (k : ℕ) (S : ℤ → Prop) : Prop :=
  ∀ x d : ℤ, 0<d → (∀ i : ℕ, i<k → S (x+(i:ℤ)*d)) → False

theorem signed_maximum {N k : ℕ} (hN : 0<N) (hk : 2≤k) :
    ∃ E : Finset ℤ, E⊆Icc 0 (N:ℤ) ∧ PositiveFree k (·∈E) ∧ 0<E.card ∧
      E.card=Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  obtain ⟨A,hA,hf,hm,hn⟩ := Erdos142Ambient.official_extremizer hN (show 0<K by omega)
  let E := A.image (fun x : ℕ => (x:ℤ))
  have hc : E.card=A.card := card_image_of_injective _ (fun _ _ h => Int.natCast_inj.mp h)
  have hbox : E⊆Icc 0 (N:ℤ) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have hb := mem_Icc.mp (hA hi)
    exact mem_Icc.mpr ⟨by omega,by exact_mod_cast hb.2⟩
  refine ⟨E,hbox,?_,hc ▸ card_pos.mpr hn,hc.trans hm⟩
  intro a d hd hall
  have ha := (mem_Icc.mp (hbox (hall 0 (by omega)))).1
  have h₀ : 0≤a := by simpa using ha
  apply (Erdos142Ambient.official_free_iff _ _ hk).mp hf a.toNat d.toNat (by omega)
  intro i hi
  obtain ⟨v,hv,he⟩ := mem_image.mp (hall i hi)
  have hv' : v=a.toNat+i*d.toNat := by
    apply Int.natCast_inj.mp
    push_cast
    simpa [Int.toNat_of_nonneg h₀,Int.toNat_of_nonneg hd.le] using he
  change a.toNat+i*d.toNat∈A
  rwa [← hv']

theorem expanded_positive {k : ℕ} (hk : 4≤k) (E : Finset ℤ)
    (hf : PositiveFree k (·∈E)) (t h : ℤ) : PositiveFree k (expanded E t h) := by
  intro x d hd hall
  obtain ⟨a,_,ha⟩ := hall 0 (by omega)
  obtain ⟨b,_,hb⟩ := hall 1 (by omega)
  obtain ⟨c,_,hc⟩ := hall 2 (by omega)
  obtain ⟨f,_,hf'⟩ := hall 3 (by omega)
  change |x+0*d-(5*a+h)|≤1 at ha
  change |x+1*d-(5*b+h)|≤1 at hb
  change |x+2*d-(5*c+h)|≤1 at hc
  change |x+3*d-(5*f+h)|≤1 at hf'
  rw [abs_le] at ha hb hc hf'
  have hab : a+c=2*b := by omega
  have hbc : b+f=2*c := by omega
  have hstep : d=5*(b-a) := by omega
  apply hf ((x-h+1)/5-t) (b-a) (by omega)
  intro i hi
  obtain ⟨u,hu,near⟩ := hall i hi
  rw [abs_le] at near
  have he : (x+(i:ℤ)*d-h+1)/5=u := by omega
  have hq : (x+(i:ℤ)*d-h+1)/5=(x-h+1)/5+(i:ℤ)*(b-a) := by
    rw [hstep,show x+(i:ℤ)*(5*(b-a))-h+1=x-h+1+5*((i:ℤ)*(b-a)) by ring,
      Int.add_mul_ediv_left _ _ (by decide)]
  rwa [show (x-h+1)/5-t+(i:ℤ)*(b-a)=u-t by omega]

def translateBudget (N r : ℕ) := (Nat.log 2 (N+1)+1)*((2*N+1)/r+1)

theorem translated_interval_cover {N : ℕ} (E : Finset ℤ) (hE : E⊆Icc 0 (N:ℤ)) (he : 0<E.card) :
    ∃ t : ℕ → ℤ, ∀ u∈Icc 0 (N:ℤ), ∃ i<translateBudget N E.card, u-t i∈E := by
  let b := (2*N+1)/E.card+1
  have hb : 2*N+1≤b*E.card := by
    have hh := Nat.div_add_mod (2*N+1) E.card
    have hr := Nat.mod_lt (2*N+1) he
    dsimp only [b]; rw [Nat.add_mul,one_mul,Nat.mul_comm ((2*N+1)/E.card)]
    omega
  refine ⟨fun i => LTS142.Translates.shift E hE (LTS142.Translates.rest E hE i),?_⟩
  intro u hu
  have hem := LTS142.Translates.rest_empty E hE he hb
  apply LTS142.Translates.covered_before E hE _ hu
  change u∉LTS142.Translates.rest E hE ((Nat.log 2 (N+1)+1)*b)
  rw [hem]; simp

noncomputable def labelBudget (k N : ℕ) := 5*translateBudget N (Set.IsAPOfLengthFree.maxCard k N)

theorem optimum_layers {N k : ℕ} (hn : 0<N) (hk : 4≤k) :
    ∃ H : ℤ → ℤ → Prop, (∀ j, PositiveFree k (H j)) ∧ ∀ x : ℤ, 0≤x → x≤N →
      ∃ j : ℤ, 0≤j ∧ j<(labelBudget k N:ℤ) ∧ ∀ z : ℤ, |z-x|≤1 → H j z := by
  obtain ⟨E,hE,hf,he,hm⟩ := signed_maximum hn (by omega : 2≤k)
  obtain ⟨t,ht⟩ := translated_interval_cover E hE he
  let H (j : ℤ) := expanded E (t (j/5).toNat) (j%5)
  refine ⟨H,fun j => expanded_positive hk E hf _ _,?_⟩
  intro x hx hx'
  let u := x/5
  have hu : u∈Icc 0 (N:ℤ) := mem_Icc.mpr ⟨by dsimp [u]; omega,by dsimp [u]; omega⟩
  obtain ⟨i,hi,hit⟩ := ht u hu
  let j := x%5+5*(i:ℤ)
  have hj : j/5=i := by dsimp [j]; omega
  have hmod : j%5=x%5 := by dsimp [j]; omega
  have hbudget : (labelBudget k N:ℤ)=5*(translateBudget N E.card:ℤ) := by simp [labelBudget,hm]
  refine ⟨j,by dsimp [j]; omega,by rw [hbudget]; dsimp [j]; omega,?_⟩
  intro z hz
  refine ⟨u,?_,?_⟩
  · rw [hj,Int.toNat_natCast]; exact hit
  · rw [hmod,show 5*u+x%5=x by dsimp [u]; omega]; exact hz

end LTS142.Rulers

import ManuscriptInterface
import Mathlib.Algebra.Field.ZMod

namespace LTS142.PublishedDensity
open Finset Filter

def CyclicAP {p : ℕ} (E : Finset (ZMod p)) (k : ℕ) : Prop :=
    ∃ a d : ZMod p, d≠0 ∧ ∀ i : ℕ, i<k → a+(i:ZMod p)*d∈E

theorem cyclic_cap {p k : ℕ} [NeZero p] (hk : 2≤k) {E : Finset (ZMod p)} (hf : ¬CyclicAP E k) :
    E.card≤extremalNumber k p := by
  classical
  let B := E.image (fun x => x.val+1)
  have sub : B⊆Icc 1 p := by
    intro q h; obtain ⟨x,hx,rfl⟩:=mem_image.mp h
    exact mem_Icc.mpr ⟨by omega,by have := ZMod.val_lt x; omega⟩
  have size : B.card=E.card := card_image_of_injective _ (by
    intro x y e; apply ZMod.val_injective p; exact Nat.add_right_cancel e)
  have free : APFree (B:Set ℕ) k := by
    rintro ⟨a,d,hd,inside⟩; apply hf
    have ha : a∈B := by simpa using inside 0 (by omega)
    have hm : a+d∈B := by simpa using inside 1 (by omega)
    have hapos := (mem_Icc.mp (sub ha)).1
    have dh : d<p := by have := (mem_Icc.mp (sub hm)).2; omega
    have dn : (d:ZMod p)≠0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff]; intro h; exact (Nat.le_of_dvd hd h).not_gt dh
    refine ⟨(a:ZMod p)-1,(d:ZMod p),dn,?_⟩
    intro i hi; obtain ⟨x,hx,he⟩ := mem_image.mp (show a+i*d∈B from inside i hi)
    have eq : (x:ZMod p)+1=(a:ZMod p)+(i:ZMod p)*d := by
      have he' := congrArg (fun n : ℕ => (n:ZMod p)) he
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,ZMod.natCast_zmod_val] using he'
    rwa [show (a:ZMod p)-1+(i:ZMod p)*d=x by linear_combination -eq]
  rw [←size]; exact le_sup (s:=((Icc 1 p).powerset.filter (fun S : Finset ℕ => APFree (S:Set ℕ) k))) (f:=card)
    (mem_filter.mpr ⟨mem_powerset.mpr sub,free⟩)

theorem cyclic_bound {k : ℕ} (hk : 2≤k) (input : QuantitativeDensityBound k) :
    ∃ C c η : ℝ, 0<C ∧ 0<c ∧ 0<η ∧
      ∀ (p : ℕ) [NeZero p], 3≤p → ∀ E : Finset (ZMod p), ¬CyclicAP E k →
        (E.card:ℝ)≤C*p*Real.exp (-c*(Real.log (Real.log p))^(1+η)) := by
  obtain ⟨C,c,η,hC,hc,he,b⟩ := input
  exact ⟨C,c,η,hC,hc,he,fun p _ hp E hn => (by exact_mod_cast cyclic_cap hk hn : (E.card:ℝ)≤extremalNumber k p).trans (b p hp)⟩

theorem cyclic_detector {k : ℕ} (hk : 2≤k) (input : QuantitativeDensityBound k) :
    ∃ A c : ℝ, 1<A ∧ 0<c ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ E : Finset (ZMod p),
      (p:ℝ)*Real.exp (-c*(Real.log (Real.log p))^A)<E.card → CyclicAP E k := by
  obtain ⟨C,c,η,hC,hc,he,b⟩ := cyclic_bound hk input
  refine ⟨1+η,c/2,by linarith,by positivity,?_⟩
  filter_upwards [eventual_loglog_power (show 0<1+η by linarith) (2*Real.log C/c),eventually_ge_atTop 3] with p hp h3
  intro _ E size
  by_contra hn; have cap := b p h3 E hn
  have cexp : C*Real.exp (-c*(Real.log (Real.log p))^(1+η))≤Real.exp (-(c/2)*(Real.log (Real.log p))^(1+η)) := by
    nth_rw 1 [←Real.exp_log hC]; rw [←Real.exp_add,Real.exp_le_exp]
    have z := (div_le_iff₀ hc).mp hp
    linarith only [z]
  have u := mul_le_mul_of_nonneg_left cexp (Nat.cast_nonneg (α:=ℝ) p)
  linarith only [size,cap,show C*p*Real.exp (-c*(Real.log (Real.log p))^(1+η))≤_ by simpa only [mul_left_comm,mul_assoc,mul_comm] using u]
end LTS142.PublishedDensity

import EnergyTransfer
import PopularSteps
import StandardPhase

namespace Erdos142Ambient
open Finset Erdos142Fourier Erdos142Window Erdos142Arcs Erdos142Direct
variable {p : ℕ} [NeZero p]

theorem lift_starts_sum {S : Finset ℕ} {N d : ℕ} (hS : S⊆Icc 1 N) (hNp : 2*N<p)
    (hd : 2*d≤N) :
    (∑ x : ZMod p, ind (liftSet p S) x*ind (liftSet p S) (x+d)*ind (liftSet p S) (x+2*d)) =
      ((starts S d).card:ℝ) := by
  have h (x : ZMod p) :
      ind (liftSet p S) x*ind (liftSet p S) (x+d)*ind (liftSet p S) (x+2*d) =
        ind (liftSet p (starts S d)) x := by
    by_cases hx : x.val∈S
    · have hxn := (mem_Icc.mp (hS hx)).2
      have he₁ : x+(d:ZMod p)=((x.val+d:ℕ):ZMod p) := by simp
      have he₂ : x+2*(d:ZMod p)=((x.val+2*d:ℕ):ZMod p) := by simp
      simp only [ind,mem_lift,he₁,he₂,ZMod.val_natCast_of_lt (by omega : x.val+d<p),
        ZMod.val_natCast_of_lt (by omega : x.val+2*d<p),starts,mem_filter,hx,if_true,one_mul,true_and]
      split <;> split <;> simp_all
    · simp [ind,starts,hx]
  simp only [h,sum_ind]
  rw [card_lift]
  exact fun x hx => ((mem_Icc.mp (hS (mem_filter.mp hx).1)).2).trans_lt (by omega)

/-- If the minor Fourier coefficients have sufficiently small total
energy (estimated here from their supremum), at least 90% of A starts
a triple at each positive interior grid step. -/
theorem rich_if_no_witness {S : Finset ℕ} {N D p : ℕ} (hS : S⊆Icc 1 N)
    (hD : 2≤D) (hp : p.Prime) (hNp : 2*N<p) (hpN : p<4*N)
    (hbase : 10^13*loss D≤N) {s : ℝ} (hs : 0≤s) (henergy : (p:ℝ)^2*s^2≤S.card/1000)
    (hnw : ¬ witness S N D p hp (density S N) s) :
    ∀ e : ℕ, e<N/(10^9*loss D) → 9*(S.card:ℝ)/10 ≤ ((starts S (stride D*e)).card:ℝ) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let Q := stride D
  let m := N/(10^9*loss D)
  let m₀ := N/D^4
  let U := modes (p:=p) D m₀
  let A := liftSet p S
  let I := interval p N
  let χ := standardCharacter p
  let α := density S N
  let δ : ℝ := S.card/(p:ℝ)
  let c := balancedCoeff χ A I α
  let M := smoothModel χ I α (low U c)
  let v := grid p m Q
  let bad := badCenters (p:=p) N (2*Q*m)
  let E := fun x => if x∈bad then 2*α else α/1000
  have hn : 0<N := by omega
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hQ : 0<Q := stride_pos D
  have sc : ScaleFacts N D Q p m m₀ := scales hD hQ hNp hbase
  have ⟨ha,hu,hden⟩ := density_facts hS hn
  have hmean : (p:ℝ)*δ=S.card := by dsimp [δ]; field_simp
  have hAc : A.card=S.card := card_lift S fun x hx => (mem_Icc.mp (hS hx)).2.trans_lt (by omega)
  have hIc : I.card=N := card_interval (by omega)
  have hAI : A⊆I := fun _ hx => (mem_lift ..).mpr (hS ((mem_lift ..).mp hx))
  have hp₄ : (p:ℝ)≤4*N := by exact_mod_cast hpN.le
  have hαδ : α≤4*δ := by
    apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ hp'
    have hh := mul_le_mul_of_nonneg_right hp₄ ha
    change (N:ℝ)*α=S.card at hden
    nlinarith only [hh,hden,hmean]
  have hcoef := (coeff_bounds χ A I hAI α δ ha hu (by rwa [hIc,hAc]) (by rwa [hAc])
    (by rw [hIc]; exact_mod_cast hNp.le)).1
  have hhigh (j) : ‖high U c j‖≤s := by
    by_cases h : j∈U
    · simpa [high,h] using hs
    · simp only [high,if_neg h]
      exact le_of_lt (lt_of_not_ge fun hh => hnw ⟨j,h,hh⟩)
  have hid (x) : ((ind A x-M x:ℝ):ℂ)=wave χ (high U c) x :=
    (split_model_ident χ A I U α (fun j => modes_neg _ _ j) x).1
  have hres : (∑ x, (ind A x-M x)^2)≤(p:ℝ)*δ/1000 := by
    rw [hmean]; exact (residual_energy χ _ _ _ _ hhigh hid).trans henergy
  have hedge : (∑ x, (E x)^2) ≤ (p:ℝ)*δ/1000 :=
    square_edge_budget bad ha hu hαδ (bad_fraction sc hNp.le (by omega))
  intro e he
  let i : Fin m := ⟨e,he⟩
  let j : Fin m := ⟨0,sc.mpos⟩
  let d := Q*e
  have hgrid : v i-v j=(d:ZMod p) := by simp [v,grid,i,j,d]
  have hvar (n : ℕ) (hn₂ : n≤2) (x) :
      |M (x+(n:ZMod p)*(d:ZMod p))-M x|≤E x := by
    rw [← hgrid]
    exact model_shift χ sc hD hp hpN.le (by omega) (fun _ h₁ h₂ => dvd_stride h₁ h₂)
      (generator_bound sc.pbig) rfl c α ha hcoef i j x n hn₂
  have ht : ∀ t∈({(d:ZMod p),2*(d:ZMod p)}:Finset (ZMod p)),
      (∑ x, (ind A x-ind A (x+t))^2) ≤ 9*((p:ℝ)*δ)/1000 := by
    intro t ht
    rcases mem_insert.mp ht with he|he
    · subst t
      exact translation_defect _ M E _ δ hres hedge (by simpa using hvar 1 (by decide))
    · rw [mem_singleton] at he; subst t
      exact translation_defect _ M E _ δ hres hedge (by simpa using hvar 2 (by decide))
  have hh := triple_of_defect A (d:ZMod p) δ (by rw [hAc,hmean]) ht
  have htwo : 2*d≤N := by
    have hh₁ := Nat.mul_le_mul_left Q he.le
    have hD₁ : 0<D^9 := pow_pos (by omega) _
    have hb₁ : 2≤10^9*D^9 := by omega
    exact (Nat.mul_le_mul hb₁ hh₁).trans sc.step_budget
  rw [hAc] at hh
  exact hh.trans_eq (lift_starts_sum hS hNp htwo)

end Erdos142Ambient

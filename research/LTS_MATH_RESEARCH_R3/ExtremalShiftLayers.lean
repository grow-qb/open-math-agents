import GreedyShiftCover
import PlantedLifetime

namespace LTS142.Rulers
open Finset

/-- Read an official extremizer as a four-free subset of the integers. -/
theorem signed_extremizer {N : ℕ} (hN : 0<N) :
    ∃ E : Finset ℤ, E⊆Icc 0 (N:ℤ) ∧ NoFour (·∈E) ∧ 0<E.card ∧
      E.card=Set.IsAPOfLengthFree.maxCard 4 N := by
  obtain ⟨A,hA,hf,hm,hn⟩ := Erdos142Ambient.official_extremizer hN (show 0<3 by decide)
  let E := A.image (fun x : ℕ => (x:ℤ))
  have hc : E.card=A.card := card_image_of_injective _ (fun _ _ h => Int.natCast_inj.mp h)
  have hbox : E⊆Icc 0 (N:ℤ) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have hb := mem_Icc.mp (hA hi)
    exact mem_Icc.mpr ⟨by omega,by exact_mod_cast hb.2⟩
  have forward {a d : ℤ} (hd : 0<d) (hall : ∀ i : Fin 4, a+(i.val:ℤ)*d∈E) : False := by
    have ha := (mem_Icc.mp (hbox (hall 0))).1
    have h₀ : 0≤a := by simpa using ha
    apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mp hf a.toNat d.toNat (by omega)
    intro i hi
    obtain ⟨v,hv,he⟩ := mem_image.mp (hall ⟨i,hi⟩)
    have hv' : v=a.toNat+i*d.toNat := by
      apply Int.natCast_inj.mp
      push_cast
      simpa [Int.toNat_of_nonneg h₀,Int.toNat_of_nonneg hd.le] using he
    change a.toNat+i*d.toNat∈A
    rw [← hv']; exact hv
  have rig : NoFour (·∈E) := by
    intro a d hall
    by_contra! h
    rcases lt_or_gt_of_ne h with hn|hp
    · apply forward (a:=a+3*d) (d:=-d) (by omega)
      intro i
      have hh := hall (Fin.rev i)
      have hr : (Fin.rev i).val=3-i.val := by fin_cases i <;> rfl
      have hi := i.isLt
      have hcast : ((Fin.rev i).val:ℤ)=3-(i.val:ℤ) := by omega
      rw [hcast] at hh
      convert hh using 1; ring
    · exact forward hp hall
  exact ⟨E,hbox,rig,hc ▸ card_pos.mpr hn,hc.trans hm⟩

/-- Expand one translated upper mask into a layer that accepts all three
neighbors of every center 5u+h with u in the original translate. -/
def expanded (E : Finset ℤ) (t h z : ℤ) : Prop :=
  ∃ u : ℤ, u-t∈E ∧ |z-(5*u+h)|≤1

theorem expanded_free (E : Finset ℤ) (hf : NoFour (·∈E)) (t h : ℤ) :
    NoFour (expanded E t h) := by
  intro x d hall
  obtain ⟨u,hu,au⟩ := hall 0
  obtain ⟨v,hv,av⟩ := hall 1
  obtain ⟨w,hw,aw⟩ := hall 2
  obtain ⟨z,hz,az⟩ := hall 3
  change |x+0*d-(5*u+h)|≤1 at au
  change |x+1*d-(5*v+h)|≤1 at av
  change |x+2*d-(5*w+h)|≤1 at aw
  change |x+3*d-(5*z+h)|≤1 at az
  rw [abs_le] at au av aw az
  have ha : u+w=2*v := by omega
  have hb : v+z=2*w := by omega
  have he : v-u=0 := by
    apply hf (u-t) (v-u)
    intro i
    fin_cases i
    · simpa using hu
    · convert hv using 1; simp
    · convert hw using 1; simp; omega
    · convert hz using 1; simp; omega
  omega

noncomputable def shiftCount (N : ℕ) : ℕ :=
  (Nat.log 2 (N+1)+1)*((2*N+1)/Set.IsAPOfLengthFree.maxCard 4 N+1)

noncomputable def adaptiveRadius (N : ℕ) : ℕ := 6241^(Nat.log 2 (5*shiftCount N)+1)

theorem comparison_layers {N : ℕ} (hN : 0<N) :
    ∃ H : ℤ → ℤ → Prop, (∀ j, NoFour (H j)) ∧ ∀ y : ℤ, 0≤y → y≤N →
      ∃ j : ℤ, 0≤j ∧ j<5*(shiftCount N:ℤ) ∧ ∀ z : ℤ, |z-y|≤1 → H j z := by
  obtain ⟨E,hE,hf,he,hm⟩ := signed_extremizer hN
  let b := (2*N+1)/E.card+1
  have hb : 2*N+1≤b*E.card := by
    have hh := Nat.div_add_mod (2*N+1) E.card
    have hr := Nat.mod_lt (2*N+1) he
    dsimp only [b]; rw [Nat.add_mul,one_mul,Nat.mul_comm ((2*N+1)/E.card)]
    omega
  let C := (Nat.log 2 (N+1)+1)*b
  have hC : C=shiftCount N := by simp only [C,b,shiftCount,hm]
  let t (i : ℕ) := LTS142.Translates.shift E hE (LTS142.Translates.rest E hE i)
  let H (j : ℤ) := expanded E (t (j/5).toNat) (j%5)
  refine ⟨H,fun j => expanded_free E hf _ _,?_⟩
  intro y hy hy'
  let u := y/5
  have hu : u∈Icc 0 (N:ℤ) := mem_Icc.mpr ⟨by dsimp [u]; omega,by dsimp [u]; omega⟩
  have hem := LTS142.Translates.rest_empty E hE he hb
  have hout : u∉LTS142.Translates.rest E hE C := by rw [show LTS142.Translates.rest E hE C=∅ from hem]; simp
  obtain ⟨i,hi,hit⟩ := LTS142.Translates.covered_before E hE C hu hout
  let j := y%5+5*(i:ℤ)
  have hj : j/5=i := by dsimp [j]; omega
  have hmod : j%5=y%5 := by dsimp [j]; omega
  have hi' : i<shiftCount N := hC ▸ hi
  refine ⟨j,by dsimp [j]; omega,by dsimp [j]; omega,?_⟩
  intro z hz
  refine ⟨u,?_,?_⟩
  · rw [hj,Int.toNat_natCast]
    exact hit
  · rw [hmod,show 5*u+y%5=y by dsimp [u]; omega]; exact hz

theorem radius_from_coloring (N : ℕ) (hN : 0<N) :
    ∃ S : ℤ → Prop, NoFour S ∧ ∀ x : ℤ, 0≤x → x≤N →
      ∃ d : ℤ, 0<d ∧ d<(adaptiveRadius N:ℤ) ∧ S (x-d) ∧ S (x+d) := by
  let m := Nat.log 2 (5*shiftCount N)
  obtain ⟨A,hA⟩ := many_rulers m
  let P := (6241:ℤ)^(m+1)
  have hp : 0<P := by dsimp [P]; positivity
  have cap : 5*(shiftCount N:ℤ)≤(2:ℤ)^(m+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) (5*shiftCount N)).le
  obtain ⟨H,hf,cover⟩ := comparison_layers hN
  refine ⟨attached A H,attached_free hp A H hf,?_⟩
  intro x hx hx'
  have hq : x/P≤N := by
    apply (Int.ediv_le_iff_le_mul hp).mpr
    nlinarith only [hx',mul_le_mul_of_nonneg_left (show (1:ℤ)≤P by omega) (Int.natCast_nonneg N),hp]
  obtain ⟨j,hj,hc,hh⟩ := cover (x/P) (Int.ediv_nonneg hx hp.le) hq
  obtain ⟨d,hd,hp',ha,hb⟩ := attached_local hp A hA H x ⟨j,hj,hc.trans_le cap,hh⟩
  exact ⟨d,hd,by simpa only [adaptiveRadius,m,Nat.cast_pow,Nat.cast_ofNat] using hp',ha,hb⟩

end LTS142.Rulers

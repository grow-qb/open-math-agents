import StrictExtremalGap

namespace LTS142.Gap
open Finset LTS142.Boundary

/-- Explicit four-free competitors needed only at catalog lengths ≥6. -/
def competitor : ℕ → Finset ℕ
  | 6 => {1,2,3,5,6}
  | 11 => {1,2,3,5,6,8,9,10}
  | 13 => {1,2,3,6,7,8,10,11,13}
  | 14 => {1,2,3,5,6,8,12,13,14}
  | 15 => {1,2,4,5,7,8,9,12,14,15}
  | 42 => {1,2,3,5,6,8,9,10,16,17,19,21,22,26,32,33,34,37,38,39,41,42}
  | _ => ∅

def cleanFour (W : Finset ℕ) : Bool :=
  decide (∀ a∈W, ∀ b∈W, a<b → b+(b-a)∈W → b+2*(b-a)∉W)

theorem cleanFour_sound {W : Finset ℕ} (hw : cleanFour W=true) :
    (W:Set ℕ).IsAPOfLengthFree (4:ℕ) := by
  apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mpr
  intro a d hd hall
  have ha : a∈W := by simpa using hall 0 (by decide)
  have hb : a+d∈W := by simpa using hall 1 (by decide)
  have hc : a+2*d∈W := hall 2 (by decide)
  have he : a+3*d∈W := hall 3 (by decide)
  have h := of_decide_eq_true hw a ha (a+d) hb (by omega)
  rw [show a+d+(a+d-a)=a+2*d by omega,show a+d+2*(a+d-a)=a+3*d by omega] at h
  exact h hc he

set_option maxRecDepth 16000 in
theorem finite_competitors : ∀ n : Fin 54, 3≤n.val → n.val≠4 → n.val≠5 →
    (boundaryCatalog n.val).all (fun s => decide (s.length<(competitor n.val).card))=true ∧
    competitor n.val⊆Icc 1 n.val ∧ cleanFour (competitor n.val)=true := by decide

/-- Exact strict comparison for all positive lengths other than 1,2,4,5;
the four exceptional lengths have equal three- and four-free maxima. -/
theorem strict_all {n : ℕ} (hn : 3≤n) (h4 : n≠4) (h5 : n≠5) : extrem 3 n<extrem 4 n := by
  obtain ⟨S,hs,hf,hm,_⟩ := Erdos142Ambient.official_extremizer (N:=n) (by omega) (show 0<2 by decide)
  by_contra! he
  have hmax : extrem 4 n≤S.card := by rwa [hm]
  obtain ⟨hu,s,hcat,hmem⟩ := (all_traces (n:=n) (by omega)).mp (equality_forces_trace hs hf hmax)
  obtain ⟨hc,hbox,hclean⟩ := finite_competitors ⟨n,by omega⟩ hn h4 h5
  have big := of_decide_eq_true (List.all_eq_true.mp hc s hcat)
  have sub : S⊆s.toFinset.image (fun v => v+1) := by
    intro u hu
    have hpos := (mem_Icc.mp (hs hu)).1
    have hh : u-1+1=u := by omega
    exact mem_image.mpr ⟨u-1,List.mem_toFinset.mpr ((hmem _).mp (by rwa [hh])),hh⟩
  have size := (card_le_card sub).trans (card_image_le.trans (List.toFinset_card_le s))
  have cap := LTS142.Rulers.four_cap hbox (cleanFour_sound hclean)
  change (competitor n).card≤extrem 4 n at cap
  change s.length<(competitor n).card at big
  omega

end LTS142.Gap

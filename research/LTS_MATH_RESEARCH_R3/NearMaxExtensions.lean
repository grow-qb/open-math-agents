import SameIntervalPlanting
import UniformGap

namespace LTS142.ExtensionGraph
open Finset Filter Asymptotics LTS142.Planting LTS142.Gap

theorem all_rows_card (n : ℕ) : Fintype.card (Row n)=3*n^2 := by
  let e : Row n ≃ (Fin n × Fin n × Fin 3) :=
    { toFun := fun r => (r.head,r.tail,r.tag)
      invFun := fun r => ⟨r.1,r.2.1,r.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa [pow_two,mul_assoc,mul_left_comm,mul_comm] using Fintype.card_congr e

theorem monotone_length {A : Finset ℕ} {k l : ℕ} (hk : 2≤k) (hl : k≤l)
    (h : (A:Set ℕ).IsAPOfLengthFree k) : (A:Set ℕ).IsAPOfLengthFree l := by
  apply (Erdos142Ambient.official_free_iff _ _ (by omega)).mpr
  intro a d hd hall; exact (Erdos142Ambient.official_free_iff _ _ hk).mp h a d hd (fun i hi => hall i (by omega))

/-- The extension graph can be prescribed at a true Roth extremizer after
a bounded loss, within the original interval. -/
theorem near_max_extensions (n K N : ℕ) (E : Fin n → Fin n → Prop) (orient : ∀ i j, E i j → i<j)
    (space : 2*(5*projectionBound n+1)≤N)
    (room : 2*K*(3*n^2)*(1+64*(extrem 3 N+3*n^2))≤N) :
    ∃ (A : Finset ℕ) (v : Fin n → ℕ), A⊆Icc 1 N ∧ (A:Set ℕ).IsAPOfLengthFree (3:ℕ) ∧
      K*(extrem 3 N-A.card)≤extrem 3 N ∧ Function.Injective v ∧
      (∀ i, v i∈Icc 1 N ∧ v i∉A) ∧
      ∀ S : Finset (Fin n), ((A∪S.image v:Finset ℕ):Set ℕ).IsAPOfLengthFree (4:ℕ) ↔
        ∀ i j, E i j → i∈S → j∈S → False := by
  classical
  obtain ⟨m⟩ := exists_model n
  let base := family m E (fun _ => False)
  let v (i : Fin n) := position m (node i)
  let P := family m E (fun _ => True)
  have incP {C : Fin n → Prop} : family m E C⊆P := by
    intro x hx; obtain ⟨r,h,rfl⟩ := family_member.mp hx; apply family_member.mpr; refine ⟨r,?_,rfl⟩
    rcases h with ⟨w,eq,_⟩|h
    · exact Or.inl ⟨w,eq,trivial⟩
    · exact Or.inr h
  have vP (i : Fin n) : v i∈P := family_member.mpr ⟨node i,Or.inl ⟨rfl,rfl,trivial⟩,rfl⟩
  have size : P.card≤3*n^2 := by
    exact (card_image_le.trans (card_filter_le _ _)).trans_eq ((card_univ).trans (all_rows_card n))
  obtain ⟨X,hX,free,ext,_⟩ := Erdos142Ambient.official_extremizer (N:=N) (by omega) (show 0<2 by decide)
  change X.card=extrem 3 N at ext
  obtain ⟨t,B,_,bsub,damage,disj,rangeOK,localEq⟩ := same_interval (by omega : 5*projectionBound n+1≤N)
    4 X P hX (family_in_range m E _)
  let A := B∪base.image (fun x => t+x)
  have fB : (B:Set ℕ).IsAPOfLengthFree (3:ℕ) := fun s hs h => free s (hs.trans bsub) h
  have fA : (A:Set ℕ).IsAPOfLengthFree (3:ℕ) :=
    (localEq base incP 3 (by decide) (by decide)).mpr ⟨fB,base_free m E⟩
  have damage' := retention (show 0<N by omega) space damage (K:=K) (by
    rw [ext]; norm_num; exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ size)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 64 (Nat.add_le_add_left size _)) _)).trans room)
  have inj := vertex_injective m
  refine ⟨A,fun i => t+v i,?_,fA,?_,fun _ _ eq => inj (Nat.add_left_cancel eq),?_,?_⟩
  · intro x hx; apply rangeOK; rcases mem_union.mp hx with hb|hp
    · exact mem_union_left _ hb
    · exact mem_union_right _ ((image_subset_image (incP (C:=fun _ => False))) hp)
  · rw [←ext]; exact (Nat.mul_le_mul_left K (Nat.sub_le_sub_left (card_le_card (subset_union_left : B⊆A)) _)).trans damage'
  · intro i; refine ⟨rangeOK (mem_union_right _ (mem_image.mpr ⟨_,vP i,rfl⟩)),?_⟩
    intro h; rcases mem_union.mp h with hb|hb
    · exact disjoint_left.mp disj hb (mem_image.mpr ⟨_,vP i,rfl⟩)
    · obtain ⟨x,hx,eq⟩ := mem_image.mp hb
      have hEq : x = v i := Nat.add_left_cancel eq
      rw [hEq] at hx
      exact node_outside m E i hx
  · intro S
    let Q := family m E (fun i => i∈S)
    have shape : A∪S.image (fun i => t+v i)=B∪Q.image (fun x => t+x) := by
      dsimp [A,Q,base,v]; rw [family_eq,image_union,image_image,union_assoc]; rfl
    rw [shape,localEq Q incP 4 (by decide) (by decide),and_iff_right (monotone_length (by decide : 2≤3) (by decide : 3≤4) fB)]
    exact ⟨fun h i j e hi hj => edge_sufficient m (orient i j e) e hi hj h,edge_necessary m E _⟩

theorem eventual_room (n K : ℕ) : ∀ᶠ N : ℕ in atTop,
    2*K*(3*n^2)*(1+64*(extrem 3 N+3*n^2))≤N := by
  let a := 2*K*(3*n^2)
  let b := a*(1+64*(3*n^2))
  let c := 64*a+1
  have cp : (0:ℝ)<c := by dsimp [c]; positivity
  have eps : 0<(1:ℝ)/(2*c) := by positivity
  have h := (isLittleO_iff.mp rothNumberNat_isLittleO_id) eps
  filter_upwards [h,eventually_ge_atTop (2*b)] with N hr hn
  simp only [Real.norm_natCast] at hr
  have rr : 2*c*rothNumberNat N≤N := by
    have z : (rothNumberNat N:ℝ)≤(N:ℝ)/(2*c) := by convert hr using 1 <;> ring
    exact_mod_cast (show (2*(c:ℝ))*(rothNumberNat N:ℝ)≤N by
      have h := (le_div_iff₀ (by positivity : (0:ℝ)<2*c)).mp z; linarith)
  change a*(1+64*(extrem 3 N+3*n^2))≤N
  simp only [extrem,Erdos142Ambient.official_r3_eq]
  change 2*(64*a+1)*rothNumberNat N≤N at rr
  change 2*(a*(1+64*(3*n^2)))≤N at hn
  nlinarith only [rr,hn,Nat.zero_le (rothNumberNat N)]

/-- Every finite ordered simple graph occurs arbitrarily close to the actual Roth number at every sufficiently large ambient length. -/
theorem eventual_near_max_extensions (n K : ℕ) (E : Fin n → Fin n → Prop) (orient : ∀ i j, E i j → i<j) :
    ∀ᶠ N : ℕ in atTop,
    ∃ (A : Finset ℕ) (v : Fin n → ℕ), A⊆Icc 1 N ∧ (A:Set ℕ).IsAPOfLengthFree (3:ℕ) ∧
      K*(extrem 3 N-A.card)≤extrem 3 N ∧ Function.Injective v ∧
      (∀ i, v i∈Icc 1 N ∧ v i∉A) ∧
      ∀ S : Finset (Fin n), ((A∪S.image v:Finset ℕ):Set ℕ).IsAPOfLengthFree (4:ℕ) ↔
        ∀ i j, E i j → i∈S → j∈S → False := by
  filter_upwards [eventual_room n K,eventually_ge_atTop (2*(5*projectionBound n+1))] with N room space
  exact near_max_extensions n K N E orient space room

end LTS142.ExtensionGraph

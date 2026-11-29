import ExtensionEmbedding

namespace LTS142.ExtensionGraph
open Finset

theorem four_in_set {A : Finset ℕ} {x y z t : ℕ} (hx : x∈A) (hy : y∈A) (hz : z∈A) (ht : t∈A)
    (diff : x≠y) (e₁ : x+z=2*y) (e₂ : y+t=2*z) : ¬(A:Set ℕ).IsAPOfLengthFree (4:ℕ) := by
  intro free; have no := (Erdos142Ambient.official_free_iff A 4 (by decide)).mp free
  rcases lt_or_gt_of_ne diff with h|h
  · apply no x (y-x) (by omega); intro i hi; interval_cases i
    · simpa using hx
    · rwa [show x+1*(y-x)=y by omega]
    · rwa [show x+2*(y-x)=z by omega]
    · rwa [show x+3*(y-x)=t by omega]
  · apply no t (z-t) (by omega); intro i hi; interval_cases i
    · simpa using ht
    · rwa [show t+1*(z-t)=z by omega]
    · rwa [show t+2*(z-t)=y by omega]
    · rwa [show t+3*(z-t)=x by omega]

theorem edge_sufficient {n : ℕ} (m : Model n) {E C} {i j : Fin n}
    (lt : i<j) (edge : E i j) (ci : C i) (cj : C j) :
    ¬((family m E C):Set ℕ).IsAPOfLengthFree (4:ℕ) := by
  have vertex (k : Fin n) (ck : C k) : position m (node k)∈family m E C :=
    family_member.mpr ⟨_,Or.inl ⟨rfl,rfl,ck⟩,rfl⟩
  have first : position m (second i j)∈family m E C :=
    family_member.mpr ⟨_,Or.inr ⟨Or.inl rfl,lt,edge⟩,rfl⟩
  have last : position m (third i j)∈family m E C :=
    family_member.mpr ⟨_,Or.inr ⟨Or.inr rfl,lt,edge⟩,rfl⟩
  apply four_in_set (vertex i ci) (vertex j cj) first last (fun e => lt.ne (vertex_injective m e))
  all_goals
    apply Int.ofNat_inj.mp
    push_cast; simp only [position_cast,linear,node,second,third,weight]
    norm_num <;> ring

theorem family_eq {n : ℕ} (m : Model n) (E) (S : Finset (Fin n)) :
    family m E (fun i => i∈S)=family m E (fun _ => False)∪S.image (fun i => position m (node i)) := by
  classical
  ext x; rw [family_member,mem_union,mem_image]
  constructor
  · rintro ⟨r,ha,rfl⟩
    rcases ha with ⟨h,t,c⟩|⟨h,t,e⟩
    · right; refine ⟨r.head,c,?_⟩
      have hcoord : coord (node r.head)=coord r := by funext j; rw [show coord r j=atom r.head j by simp [coord,h]]; simp [node,coord,weight]
      exact position_of_coord m hcoord
    · left; exact family_member.mpr ⟨r,Or.inr ⟨h,t,e⟩,rfl⟩
  · rintro (hx|⟨i,hi,rfl⟩)
    · obtain ⟨r,ha,eq⟩ := family_member.mp hx
      rcases ha with ⟨_,_,f⟩|h
      · exact f.elim
      · exact ⟨r,Or.inr h,eq⟩
    · exact ⟨node i,Or.inl ⟨rfl,rfl,hi⟩,rfl⟩

theorem node_outside {n : ℕ} (m : Model n) (E) (i : Fin n) :
    position m (node i)∉family m E (fun _ => False) := by
  intro hx; obtain ⟨r,hr,eq⟩ := family_member.mp hx
  apply one_of_atom hr (i:=i)
  intro j; have e := congrFun (coord_of_position m eq) j
  simpa [node,coord,weight] using e

/-- Every finite graph is the exact incompatibility graph for adjoining
designated points to a three-free base. This holds simultaneously for
every subset of the candidates in an interval of length 135 n^6+1. -/
theorem universal_extensions (n : ℕ) (E : Fin n → Fin n → Prop) (orient : ∀ i j, E i j → i<j) :
    ∃ (A : Finset ℕ) (v : Fin n → ℕ), A⊆Icc 1 (5*projectionBound n+1) ∧
      (A:Set ℕ).IsAPOfLengthFree (3:ℕ) ∧ Function.Injective v ∧
      (∀ i, v i∈Icc 1 (5*projectionBound n+1) ∧ v i∉A) ∧
      ∀ S : Finset (Fin n), ((A∪S.image v:Finset ℕ):Set ℕ).IsAPOfLengthFree (4:ℕ) ↔
        ∀ i j, E i j → i∈S → j∈S → False := by
  classical
  obtain ⟨m⟩ := exists_model n
  refine ⟨family m E (fun _ => False),fun i => position m (node i),family_in_range _ _ _,
    base_free _ _,vertex_injective m,fun i => ⟨position_range _ _,node_outside _ _ _⟩,?_⟩
  intro S; rw [←family_eq]
  exact ⟨fun hf i j e hi hj => edge_sufficient m (orient i j e) e hi hj hf,edge_necessary m E _⟩

end LTS142.ExtensionGraph

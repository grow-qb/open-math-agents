import IntegerProjection
import ExtensionClassification
import SeparatedGraft

namespace LTS142.ExtensionGraph
open Finset

structure Model (n : ℕ) where
  base : Fin n → ℤ
  bound : ∀ i, 0≤base i ∧ base i≤projectionBound n
  faithful : ∀ a c d : Row n, linear base a+linear base d=2*linear base c →
    ∀ j, coord a j+coord d j=2*coord c j

theorem exists_model (n : ℕ) : Nonempty (Model n) := by
  obtain ⟨b,lo,ok⟩ := faithful_projection n; exact ⟨⟨b,lo,ok⟩⟩

def node {n : ℕ} (i : Fin n) : Row n := ⟨i,i,0⟩
def second {n : ℕ} (i j : Fin n) : Row n := ⟨j,i,1⟩
def third {n : ℕ} (i j : Fin n) : Row n := ⟨j,i,2⟩

def position {n : ℕ} (m : Model n) (r : Row n) : ℕ :=
  (linear m.base r+2*(projectionBound n:ℤ)+1).toNat

theorem linear_bounds {n : ℕ} (m : Model n) (r : Row n) :
    -2*(projectionBound n:ℤ)≤linear m.base r ∧ linear m.base r≤3*(projectionBound n:ℤ) := by
  have h := m.bound r.head; have t := m.bound r.tail; have w := weight_bounds r
  have cases : weight r=1 ∨ weight r=2 ∨ weight r=3 := by omega
  unfold linear; rcases cases with e|e|e <;> rw [e] <;> constructor <;> linarith

theorem position_cast {n : ℕ} (m : Model n) (r : Row n) :
    (position m r:ℤ)=linear m.base r+2*(projectionBound n:ℤ)+1 := by
  have h := (linear_bounds m r).1; exact Int.toNat_of_nonneg (by omega)

theorem position_range {n : ℕ} (m : Model n) (r : Row n) :
    position m r∈Icc 1 (5*projectionBound n+1) := by
  have h := linear_bounds m r; have z := position_cast m r
  apply mem_Icc.mpr; constructor <;> omega

theorem position_mid {n : ℕ} (m : Model n) {a b c : Row n}
    (h : position m a+position m c=2*position m b) : ∀ j, coord a j+coord c j=2*coord b j := by
  have e : (position m a:ℤ)+position m c=2*(position m b:ℤ) := by exact_mod_cast h
  simp only [position_cast] at e; exact m.faithful _ _ _ (by omega)

theorem position_of_coord {n : ℕ} (m : Model n) {a b : Row n} (eq : coord a=coord b) :
    position m a=position m b := by
  have e : linear m.base a=linear m.base b := by rw [←eval_linear,←eval_linear,eq]
  simp [position,e]

theorem coord_of_position {n : ℕ} (m : Model n) {a b : Row n} (eq : position m a=position m b) :
    coord a=coord b := by
  have e := position_mid m (a:=a) (b:=b) (c:=a) (by omega)
  funext i; have := e i; omega

theorem vertex_injective {n : ℕ} (m : Model n) : Function.Injective (fun i => position m (node i)) := by
  intro i j eq
  have e := congrFun (coord_of_position m eq) i
  by_contra ne; simp [coord,node,weight,atom,Ne.symm ne] at e

noncomputable def family {n : ℕ} (m : Model n) (E : Fin n → Fin n → Prop) (C : Fin n → Prop) : Finset ℕ := by
  classical
  exact (univ.filter (Allowed E C)).image (position m)

theorem family_member {n : ℕ} {m : Model n} {E C x} :
    x∈family m E C ↔ ∃ r : Row n, Allowed E C r ∧ position m r=x := by
  classical
  simp [family]

theorem family_in_range {n : ℕ} (m : Model n) (E C) : family m E C⊆Icc 1 (5*projectionBound n+1) := by
  intro x hx; obtain ⟨r,_,rfl⟩ := family_member.mp hx; exact position_range m r

theorem base_free {n : ℕ} (m : Model n) (E) :
    ((family m E (fun _ => False)):Set ℕ).IsAPOfLengthFree (3:ℕ) := by
  apply (Erdos142Ambient.official_free_iff _ 3 (by decide)).mpr
  intro a d hd inside
  obtain ⟨u,hu,eu⟩ := family_member.mp (inside 0 (by decide))
  obtain ⟨v,hv,ev⟩ := family_member.mp (inside 1 (by decide))
  obtain ⟨w,hw,ew⟩ := family_member.mp (inside 2 (by decide))
  simp only [zero_mul,add_zero,one_mul] at eu ev
  have h := base_three_free hu hv hw (position_mid m (by omega))
  have := position_of_coord m h; omega

theorem edge_necessary {n : ℕ} (m : Model n) (E C)
    (none : ∀ i j, E i j → C i → C j → False) :
    ((family m E C):Set ℕ).IsAPOfLengthFree (4:ℕ) := by
  apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mpr
  intro a d hd inside
  obtain ⟨u,hu,eu⟩ := family_member.mp (inside 0 (by decide))
  obtain ⟨v,hv,ev⟩ := family_member.mp (inside 1 (by decide))
  obtain ⟨w,hw,ew⟩ := family_member.mp (inside 2 (by decide))
  obtain ⟨z,hz,ez⟩ := family_member.mp (inside 3 (by decide))
  simp only [zero_mul,add_zero,one_mul] at eu ev
  obtain ⟨i,j,hij,ci,cj⟩ := four_forces_edge hu hv hw hz (position_mid m (by omega)) (position_mid m (by omega))
    (fun eq => by have := position_of_coord m eq; omega)
  exact none i j hij ci cj

end LTS142.ExtensionGraph

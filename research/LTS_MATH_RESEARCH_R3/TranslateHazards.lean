import UniversalExtensions

namespace LTS142.Planting
open Finset

abbrev Indices (k : ℕ) := Fin k × Fin k × Fin k

/-- Complete two labelled locations on a progression to a third location. -/
def complete {k : ℕ} (x y : ℤ) (u : Indices k) : ℤ :=
  x+((u.2.2.val:ℤ)-u.1.val)*((y-x)/((u.2.1.val:ℤ)-u.1.val))

theorem completes {k : ℕ} (a d : ℤ) (i j t : Fin k) (ne : i≠j) :
    complete (a+i.val*d) (a+j.val*d) (i,j,t)=a+t.val*d := by
  have nz : (j.val:ℤ)-i.val≠0 := by intro e; apply ne; apply Fin.ext; omega
  unfold complete; dsimp
  rw [show a+(j.val:ℤ)*d-(a+i.val*d)=d*((j.val:ℤ)-i.val) by ring,Int.mul_ediv_cancel _ nz]
  ring

theorem complete_shift {k : ℕ} (s x y : ℤ) (u : Indices k) :
    complete (s+x) (s+y) u=s+complete x y u := by
  simp only [complete,add_sub_add_left_eq_sub,add_assoc]

def hits {k : ℕ} (A P : Finset ℕ) : Finset (ℤ × ℕ) :=
  ((A ×ˢ P).image (fun e => ((e.1:ℤ)-e.2,e.1))) ∪
  (((A ×ˢ A) ×ˢ (P ×ˢ (univ:Finset (Indices k)))).image
    (fun e => (complete e.1.1 e.1.2 e.2.2-(e.2.1:ℤ),e.1.1))) ∪
  (((A ×ˢ P) ×ˢ (P ×ˢ (univ:Finset (Indices k)))).image
    (fun e => ((e.1.1:ℤ)-complete e.1.2 e.2.1 e.2.2,e.1.1)))

theorem hits_bound (k : ℕ) (A P : Finset ℕ) : (hits (k:=k) A P).card≤
    A.card*P.card*(1+k^3*(A.card+P.card)) := by
  unfold hits
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) card_image_le).trans
  have h := Nat.add_le_add (card_image_le (s:=A ×ˢ P) (f:=fun e => ((e.1:ℤ)-e.2,e.1)))
    (card_image_le (s:=(A ×ˢ A) ×ˢ (P ×ˢ (univ:Finset (Indices k)))) (f:=fun e => (complete e.1.1 e.1.2 e.2.2-(e.2.1:ℤ),e.1.1)))
  apply (Nat.add_le_add_right h _).trans
  simp [Indices,card_product]; exact le_of_eq (by ring)

theorem hit_same {k t x c : ℕ} {A P : Finset ℕ} (hx : x∈A) (hc : c∈P) (eq : x=t+c) :
    ((t:ℤ),x)∈hits (k:=k) A P := by
  apply mem_union_left _; apply mem_union_left _; apply mem_image.mpr
  exact ⟨(x,c),mem_product.mpr ⟨hx,hc⟩,by dsimp; congr 1; omega⟩

theorem hit_two_old {k t x y c : ℕ} {A P : Finset ℕ} (hx : x∈A) (hy : y∈A)
    (hc : c∈P) (u : Indices k) (eq : complete x y u=(t:ℤ)+c) : ((t:ℤ),x)∈hits (k:=k) A P := by
  apply mem_union_left _; apply mem_union_right _; apply mem_image.mpr
  exact ⟨((x,y),c,u),mem_product.mpr ⟨mem_product.mpr ⟨hx,hy⟩,mem_product.mpr ⟨hc,mem_univ _⟩⟩,by dsimp; congr 1; omega⟩

theorem hit_two_new {k t x c e : ℕ} {A P : Finset ℕ} (hx : x∈A) (hc : c∈P) (he : e∈P)
    (u : Indices k) (eq : complete ((t:ℤ)+c) ((t:ℤ)+e) u=x) : ((t:ℤ),x)∈hits (k:=k) A P := by
  apply mem_union_right _; apply mem_image.mpr
  rw [complete_shift] at eq
  exact ⟨((x,c),e,u),mem_product.mpr ⟨mem_product.mpr ⟨hx,hc⟩,mem_product.mpr ⟨he,mem_univ _⟩⟩,by dsimp; congr 1; omega⟩

end LTS142.Planting

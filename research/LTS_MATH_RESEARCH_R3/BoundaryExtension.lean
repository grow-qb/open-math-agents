import ThreeRadiusInterval

namespace LTS142.Boundary

def NoThree (A : ℕ → Prop) : Prop :=
  ∀ a d, 0<d → A a → A (a+d) → A (a+2*d) → False

/-- The old set occupies x, or the other three vertices of a four-term
progression whose second or third term is x. Coordinates start at zero. -/
def Protected (A : ℕ → Prop) (x : ℕ) : Prop := A x ∨
    (∃ d, 0<d ∧ d≤x ∧ A (x-d) ∧ A (x+d) ∧ A (x+2*d)) ∨
     ∃ d, 0<d ∧ 2*d≤x ∧ A (x-d) ∧ A (x+d) ∧ A (x-2*d)

def Holds (A : ℕ → Prop) (s : List ℕ) := ∀ v∈s, A v

def options (x : ℕ) : List (List ℕ) :=
  [[x]] ++ (List.range x).map (fun j => [x-(j+1),x+(j+1),x+2*(j+1)]) ++
    (List.range (x/2)).map fun j => [x-(j+1),x+(j+1),x-2*(j+1)]

theorem options_sound {A : ℕ → Prop} {x : ℕ} (h : Protected A x) :
    ∃ t∈options x, Holds A t := by
  rcases h with h|⟨d,hd,hu,ha,hb,hc⟩|⟨d,hd,hu,ha,hb,hc⟩
  · exact ⟨[x],by simp [options],by simpa [Holds] using h⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    refine ⟨_,List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨j,List.mem_range.mpr (by omega),rfl⟩)),?_⟩
    simpa [Holds] using And.intro ha (And.intro hb hc)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    refine ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩),?_⟩
    simpa [Holds] using And.intro ha (And.intro hb hc)

def containsThree (s : List ℕ) : Bool :=
  s.any fun a => s.any fun b => decide (a<b) && s.contains (b+(b-a))

theorem three_conflict {A : ℕ → Prop} (hf : NoThree A) {s : List ℕ}
    (hc : containsThree s=true) (hs : Holds A s) : False := by
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp hc
  obtain ⟨b,hb,hh⟩ := List.any_eq_true.mp h
  obtain ⟨hab,hz⟩ := Bool.and_eq_true_iff.mp hh
  have hab' := of_decide_eq_true hab
  have hz' : b+(b-a)∈s := by simpa using hz
  exact hf a (b-a) (by omega) (hs _ ha)
    (by rw [show a+(b-a)=b by omega]; exact hs _ hb)
    (by rw [show a+2*(b-a)=b+(b-a) by omega]; exact hs _ hz')

def Rejected (A : ℕ → Prop) (kids : List (List ℕ)) := ∀ s∈kids, ¬Holds A s

theorem no_children (A : ℕ → Prop) : Rejected A [] := by simp [Rejected]
theorem add_child {A : ℕ → Prop} {s : List ℕ} {kids : List (List ℕ)}
    (h : ¬Holds A s) (hs : Rejected A kids) : Rejected A (s::kids) := by
  intro q hq; rcases List.mem_cons.mp hq with rfl|hq
  · exact h
  · exact hs _ hq

def rejectAt (x : ℕ) (s : List ℕ) (kids : List (List ℕ)) : Bool :=
  (options x).all fun t => containsThree (s++t) ||
    kids.any fun k => k.all fun y => (s++t).contains y

theorem boundary_branch {A : ℕ → Prop} {x : ℕ} {s : List ℕ} {kids : List (List ℕ)}
    (hf : NoThree A) (hp : Protected A x) (hk : Rejected A kids) (test : rejectAt x s kids=true) :
    ¬Holds A s := by
  intro hs
  obtain ⟨t,ht,hgood⟩ := options_sound hp
  have hst : Holds A (s++t) := by
    intro y hy; rcases List.mem_append.mp hy with h|h
    · exact hs _ h
    · exact hgood _ h
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp test t ht) with bad|child
  · exact three_conflict hf bad hst
  · obtain ⟨k,hk',hs'⟩ := List.any_eq_true.mp child
    exact hk _ hk' (fun y hy => hst _ (by simpa using List.all_eq_true.mp hs' y hy))

theorem can_insert {A : ℕ → Prop} (hf : NoThree A) {x : ℕ} (h : ¬Protected A x)
    (a d : ℕ) (hd : 0<d) (hh : ∀ i : Fin 4, a+i.val*d=x ∨ A (a+i.val*d)) : False := by
  have p0 : a=x ∨ A a := by simpa using hh 0
  have p1 : a+d=x ∨ A (a+d) := by simpa using hh 1
  have p2 : a+2*d=x ∨ A (a+2*d) := hh 2
  have p3 : a+3*d=x ∨ A (a+3*d) := hh 3
  rcases p1 with rfl|hb
  · have ha := p0.resolve_left (by omega)
    have hc := p2.resolve_left (by omega)
    have he := p3.resolve_left (by omega)
    apply h; right; left
    refine ⟨d,hd,by omega,?_,?_,?_⟩ <;> first | convert ha using 1 <;> omega | convert hc using 1 <;> omega | convert he using 1 <;> omega
  rcases p2 with rfl|hc
  · have ha := p0.resolve_left (by omega)
    have he := p3.resolve_left (by omega)
    apply h; right; right
    refine ⟨d,hd,by omega,?_,?_,?_⟩ <;> first | convert hb using 1 <;> omega | convert he using 1 <;> omega | convert ha using 1 <;> omega
  rcases p0 with rfl|ha
  · exact hf (a+d) d hd hb (by convert hc using 1 <;> omega)
      (by convert p3.resolve_left (by omega) using 1 <;> omega)
  · exact hf a d hd ha hb hc

end LTS142.Boundary

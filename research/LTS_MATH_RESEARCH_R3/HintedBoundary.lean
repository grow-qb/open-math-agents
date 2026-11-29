import BoundaryExtension

namespace LTS142.Boundary

/-- Hints contain two natural numbers. The second is 0 for a previous
state, 1 for an out-of-range vertex, and d+1 for a three-progression. -/
def hintOK (bound : Option ℕ) (kids : List (List ℕ)) (s : List ℕ) (p : ℕ×ℕ) : Bool :=
  match p.2 with
  | 0 => match kids[p.1]? with
    | none => false
    | some k => k.all fun y => s.contains y
  | 1 => match bound with
    | none => false
    | some n => decide (n≤p.1) && s.contains p.1
  | d+2 => s.contains p.1 && s.contains (p.1+(d+1)) && s.contains (p.1+2*(d+1))

def Between (A : ℕ → Prop) : Option ℕ → Prop
  | none => True
  | some n => ∀ u, A u → u<n

theorem hint_sound {A : ℕ → Prop} {bound : Option ℕ} {s : List ℕ} {kids : List (List ℕ)}
    (hf : NoThree A) (hb : Between A bound) (hk : Rejected A kids) (hs : Holds A s)
    {p : ℕ×ℕ} (h : hintOK bound kids s p=true) : False := by
  obtain ⟨u,v⟩ := p
  cases v with
  | zero =>
    simp only [hintOK] at h
    split at h
    · contradiction
    · rename_i k he
      exact hk k (List.mem_of_getElem? he) (fun z hz => hs z (by simpa using List.all_eq_true.mp h z hz))
  | succ v =>
    cases v with
    | zero =>
      cases bound with
      | none => simp [hintOK] at h
      | some n =>
        have hh : n≤u ∧ u∈s := by simpa [hintOK] using h
        exact (Nat.not_lt_of_ge hh.1) (hb u (hs _ hh.2))
    | succ d =>
      have hh : (u∈s ∧ u+(d+1)∈s) ∧ u+2*(d+1)∈s := by simpa [hintOK] using h
      exact hf u (d+1) (by omega) (hs _ hh.1.1) (hs _ hh.1.2) (hs _ hh.2)

def checkOptions (bound : Option ℕ) (kids : List (List ℕ)) (s : List ℕ) :
    List (List ℕ) → List (ℕ×ℕ) → Bool
  | [], [] => true
  | t::ts, p::ps => hintOK bound kids (s++t) p && checkOptions bound kids s ts ps
  | _,_ => false

theorem checked_options {A : ℕ → Prop} {bound : Option ℕ} {kids : List (List ℕ)} {s : List ℕ}
    (hf : NoThree A) (hb : Between A bound) (hk : Rejected A kids) (hs : Holds A s)
    (opts : List (List ℕ)) (hints : List (ℕ×ℕ)) (h : checkOptions bound kids s opts hints=true) :
    ∀ t∈opts, ¬Holds A t := by
  induction opts generalizing hints with
  | nil => simp
  | cons t ts ih =>
    cases hints with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp h
      intro w hw ha
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hint_sound hf hb hk (s:=s++w) (fun _ hz =>
          (List.mem_append.mp hz).elim (hs _) (ha _)) hp
      · exact ih ps hr _ hw ha

theorem hinted_branch {A : ℕ → Prop} {bound : Option ℕ} {x : ℕ} {s : List ℕ} {kids : List (List ℕ)}
    (hf : NoThree A) (hb : Between A bound) (hp : Protected A x) (hk : Rejected A kids)
    (hints : List (ℕ×ℕ)) (test : checkOptions bound kids s (options x) hints=true) : ¬Holds A s := by
  intro hs
  obtain ⟨t,ht,h⟩ := options_sound hp
  exact checked_options hf hb hk hs _ _ test t ht h

theorem maximal_trace {A : ℕ → Prop} {n : ℕ} {s : List ℕ} (hf : NoThree A)
    (hb : Between A (some n)) (hs : Holds A s)
    (test : (List.range n).all (fun u => s.contains u || containsThree (u::s))=true) :
    ∀ u, A u ↔ u∈s := by
  intro u; refine ⟨?_,hs u⟩; intro hu
  have hh := List.all_eq_true.mp test u (List.mem_range.mpr (hb u hu))
  rcases Bool.or_eq_true_iff.mp hh with h|h
  · simpa using h
  · exfalso
    exact three_conflict hf h (by simpa [Holds] using And.intro hu hs)

end LTS142.Boundary

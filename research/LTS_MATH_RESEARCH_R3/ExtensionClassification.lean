import ExtensionRows

namespace LTS142.ExtensionGraph

theorem largest_three {I : Type*} [LinearOrder I] (a b c : I) :
    ∃ j, a≤j ∧ b≤j ∧ c≤j ∧ (a=j ∨ b=j ∨ c=j) := by
  rcases le_total a b with h|h
  · rcases le_total b c with t|t
    · exact ⟨c,h.trans t,t,le_rfl,Or.inr (Or.inr rfl)⟩
    · exact ⟨b,h,le_rfl,t,Or.inr (Or.inl rfl)⟩
  · rcases le_total a c with t|t
    · exact ⟨c,t,h.trans t,le_rfl,Or.inr (Or.inr rfl)⟩
    · exact ⟨a,le_rfl,h,t,Or.inl rfl⟩

theorem top_live {n : ℕ} {r : Row n} {j : Fin n} (h : r.head=j) : layer r j≠0 := by
  have := weight_bounds r; simp [layer,h]; omega

theorem flat_mid {n : ℕ} {a b c : Row n} {j : Fin n}
    (nz : layer a j≠0) (ab : layer a j=layer b j) (ac : layer a j=layer c j)
    (mid : ∀ t, coord a t+coord c t=2*coord b t) : coord a=coord b := by
  obtain ⟨ah,aw⟩ := nonzero_layer nz
  obtain ⟨bh,bw⟩ := nonzero_layer (r:=b) (j:=j) (by omega)
  obtain ⟨ch,cw⟩ := nonzero_layer (r:=c) (j:=j) (by omega)
  exact fixed_level_mid (ah.trans bh.symm) (ch.trans bh.symm) (by omega) (by omega) mid

theorem base_no_one {n : ℕ} {E} {r : Row n} (hr : Allowed E (fun _ => False) r) (j : Fin n) :
    layer r j≠1 := by
  obtain ⟨_,_,f⟩|⟨h,_,_⟩ := hr
  · exact f.elim
  · unfold layer; split <;> omega

theorem base_three_free {n : ℕ} {E} {a b c : Row n}
    (ha : Allowed E (fun _ => False) a) (hb : Allowed E (fun _ => False) b)
    (hc : Allowed E (fun _ => False) c) (mid : ∀ t, coord a t+coord c t=2*coord b t) : coord a=coord b := by
  obtain ⟨j,aj,bj,cj,hit⟩ := largest_three a.head b.head c.head
  have eq := mid j; rw [top_value ha aj,top_value hb bj,top_value hc cj] at eq
  have a' := layer_bounds a j; have b' := layer_bounds b j; have c' := layer_bounds c j
  have an := base_no_one ha j; have bn := base_no_one hb j; have cn := base_no_one hc j
  have live : layer a j≠0 ∨ layer b j≠0 ∨ layer c j≠0 := hit.imp top_live (Or.imp top_live top_live)
  exact flat_mid (j:=j) (by omega) (by omega) (by omega) mid

/-- A four-term progression among designated extensions must include
both vertices of an actual edge of the input graph. -/
theorem four_forces_edge {n : ℕ} {E C} {a b c d : Row n}
    (ha : Allowed E C a) (hb : Allowed E C b) (hc : Allowed E C c) (hd : Allowed E C d)
    (m₁ : ∀ t, coord a t+coord c t=2*coord b t)
    (m₂ : ∀ t, coord b t+coord d t=2*coord c t) (non : coord a≠coord b) :
    ∃ i j, E i j ∧ C i ∧ C j := by
  obtain ⟨v,av,bv,cv,top⟩ := largest_three a.head b.head c.head
  let j := max v d.head
  have vj : v≤j := le_max_left _ _
  have dj : d.head≤j := le_max_right _ _
  have hit : a.head=j ∨ b.head=j ∨ c.head=j ∨ d.head=j := by
    rcases le_total v d.head with t|t
    · exact Or.inr (Or.inr (Or.inr (max_eq_right t).symm))
    · have h : j=v := max_eq_left t
      rw [h]; tauto
  have eq := m₁ j; rw [top_value ha (av.trans vj),top_value hb (bv.trans vj),top_value hc (cv.trans vj)] at eq
  have eq' := m₂ j; rw [top_value hb (bv.trans vj),top_value hc (cv.trans vj),top_value hd dj] at eq'
  have ab := layer_bounds a j; have bb := layer_bounds b j; have cb := layer_bounds c j; have db := layer_bounds d j
  have live := hit.imp top_live (Or.imp top_live (Or.imp top_live top_live))
  by_cases e : layer a j=layer b j
  · exact (non (flat_mid (j:=j) (by omega) e (by omega) m₁)).elim
  · by_cases inc : layer a j<layer b j
    · exact edge_from_layers ha hb hc (j:=j) (by omega) (by omega) m₁
    · exact edge_from_layers hd hc hb (j:=j) (by omega) (by omega) (fun t => (add_comm _ _).trans (m₂ t))

end LTS142.ExtensionGraph

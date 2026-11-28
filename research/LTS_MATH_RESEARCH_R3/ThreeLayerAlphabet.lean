import ThreeLayerRows
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LTS142.ThreeLayer
open Finset

abbrev Symbol (R : ℕ) := (i : Fin 1536) × (Fin (4*R) × Fin (slots i.val*R))

def tNat {R : ℕ} (s : Symbol R) : ℕ := s.1.val*(4*R)+s.2.1.val

def branch (i R j : ℕ) : ℤ :=
  if i<768 then 0 else if j<2*(width i*R) then 1 else -1

def offset (i R j : ℕ) : ℤ :=
  if i<768 ∨ j<2*(width i*R) then (j:ℤ)-↑(width i*R)
  else (j:ℤ)-3*↑(width i*R)

def kTag {R : ℕ} (s : Symbol R) : ℤ := branch s.1.val R s.2.2.val
def zLift {R : ℕ} (s : Symbol R) : ℤ := 4*offset s.1.val R s.2.2.val
def vLift {R : ℕ} (s : Symbol R) : ℤ :=
  offset s.1.val R s.2.2.val + kTag s*(1536*(R:ℤ))

def encode {R : ℕ} (s : Symbol R) : ZMod (6144*R) × ZMod (6144*R) :=
  (tNat s,vLift s)

theorem lift_identity {R : ℕ} (s : Symbol R) :
    zLift s + (6144*(R:ℤ))*kTag s=4*vLift s := by
  unfold zLift vLift; ring

theorem offset_bound {i R j : ℕ} (hj : j<slots i*R) :
    |offset i R j|≤(width i*R:ℕ) := by
  unfold slots at hj
  rw [Nat.mul_assoc] at hj
  unfold offset
  rw [abs_le]
  split_ifs <;> split at hj <;> omega

theorem time_bounds {R : ℕ} (s : Symbol R) :
    (4*(s.1.val:ℤ))*R≤(tNat s:ℤ) ∧ (tNat s:ℤ)<(4*((s.1.val:ℤ)+1))*R := by
  have h := s.2.1.isLt
  unfold tNat
  push_cast
  constructor <;> nlinarith only [show (s.2.1.val:ℤ)<4*R by exact_mod_cast h,
    Nat.cast_nonneg (α:=ℤ) s.2.1.val]

theorem symbol_cell {R : ℕ} (hR : 0<R) (s : Symbol R) :
    Cell (6144*(R:ℤ)) (tNat s) (zLift s) (kTag s) := by
  let i := s.1.val
  have hj := s.2.2.isLt
  have hw : 0<width i := by
    by_contra! he
    have hz : width s.1.val=0 := Nat.eq_zero_of_le_zero he
    simp [slots,hz] at hj
  have hR' : 0<(R:ℤ) := by exact_mod_cast hR
  obtain ⟨hl,hu⟩ := time_bounds s
  have hs := offset_bound hj
  push_cast at hs
  by_cases hi : i<768
  · obtain ⟨h₁,h₂,h₃⟩ := low_row hi hw
    exact Or.inl ⟨low_box hR' h₁ h₂ h₃ (Nat.cast_nonneg _) hl hu hs,
      by simp [kTag,branch,show s.1.val<768 from hi]⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := high_row (Nat.le_of_not_gt hi) hw
    refine Or.inr ⟨high_box hR' h₁ h₂ h₃ h₄ hl hu hs,?_⟩
    simp only [kTag,branch,show ¬s.1.val<768 from hi,if_false]
    split <;> decide

theorem alphabet_card (R : ℕ) : Fintype.card (Symbol R)=4*R^2*2760198 := by
  simp only [Symbol,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  calc
    _ = ∑ i : Fin 1536, 4*R^2*slots i.val := by
      apply sum_congr rfl
      intro i _; ring
    _ = _ := by rw [← mul_sum,mesh_count]

theorem transverse_injective {i R j l : ℕ} (hR : 0<R)
    (hj : j<slots i*R) (hl : l<slots i*R)
    (he : offset i R j+branch i R j*(1536*(R:ℤ)) =
      offset i R l+branch i R l*(1536*(R:ℤ))) : j=l := by
  by_cases hi : i<768
  · simpa [offset,branch,hi] using he
  · have hw : 0<width i := by
      by_contra! hh
      have hz : width i=0 := by omega
      simp [slots,hz] at hj
    have hb := (high_row (by omega) hw).2.1
    have hh := mul_lt_mul_of_pos_right hb (show (0:ℤ)<R by exact_mod_cast hR)
    have hjb := offset_bound hj
    have hlb := offset_bound hl
    rw [abs_le] at hjb hlb
    push_cast at hjb hlb
    unfold branch at he
    simp only [hi,if_false] at he
    split_ifs at he with hj' hl' hl' <;>
      simp_all only [offset,false_or,if_true,if_false,one_mul,neg_one_mul] <;>
      push_cast at * <;> nlinarith

theorem vLift_centered {R : ℕ} (hR : 0<R) (s : Symbol R) :
    -(6144*(R:ℤ))<2*vLift s ∧ 2*vLift s<6144*(R:ℤ) := by
  have hp : 0<6144*(R:ℤ) := by positivity
  have hb := (cell_bounds hp (symbol_cell hR s)).2.2
  rw [abs_lt] at hb
  have he := lift_identity s
  change zLift s+6144*(R:ℤ)*branch s.1.val R s.2.2.val=4*vLift s at he
  unfold branch at he
  split_ifs at he <;> simp only [mul_zero,mul_one,mul_neg_one] at he <;> omega

theorem encode_injective {R : ℕ} (hR : 0<R) : Function.Injective (@encode R) := by
  intro s a he
  have hP : 0<6144*(R:ℤ) := by positivity
  have ht := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  change ((tNat s:ℕ):ZMod (6144*R))=tNat a at ht
  change ((vLift s:ℤ):ZMod (6144*R))=vLift a at hv
  have hts := (cell_bounds hP (symbol_cell hR s)).2.1
  have hta := (cell_bounds hP (symbol_cell hR a)).2.1
  let : NeZero (6144*R) := ⟨by positivity⟩
  have htn := congrArg ZMod.val ht
  rw [ZMod.val_natCast_of_lt (by exact_mod_cast hts),ZMod.val_natCast_of_lt (by exact_mod_cast hta)] at htn
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp hv
  push_cast at hj
  have hs := vLift_centered hR s
  have ha := vLift_centered hR a
  have hjb := multiple_bound (C:=1) hP hj (by constructor <;> omega)
  have hvv : vLift s=vLift a := by rw [show j=0 by omega,mul_zero] at hj; omega
  rcases s with ⟨i,f,g⟩
  rcases a with ⟨i',f',g'⟩
  change i.val*(4*R)+f.val=i'.val*(4*R)+f'.val at htn
  have hbase : 0<4*R := by positivity
  have hi : i=i' := by
    apply Fin.ext
    have hs' := congrArg (·/(4*R)) htn
    rw [mul_comm i.val (4*R),mul_comm i'.val (4*R)] at hs'
    simpa [Nat.mul_add_div hbase,Nat.div_eq_of_lt f.isLt,Nat.div_eq_of_lt f'.isLt] using hs'
  subst i'
  have hff : f=f' := Fin.ext (Nat.add_left_cancel htn)
  subst f'
  have hgg : g=g' := Fin.ext (transverse_injective hR g.isLt g'.isLt hvv)
  subst g'; rfl

end LTS142.ThreeLayer

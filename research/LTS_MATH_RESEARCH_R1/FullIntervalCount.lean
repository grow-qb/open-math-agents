import StepBarrier
import StepFibers

namespace Erdos142Ambient
open Finset Erdos142Window

theorem starts_full (N d : ℕ) : starts (Icc 1 N) d=Icc 1 (N-2*d) := by
  ext x
  simp [starts]; omega

theorem shortPairs_upper (S : Finset ℕ) {Q B : ℕ} (hQ : 0<Q) (hB : 0<B) (N : ℕ) :
    (shortPairs S Q B N).card≤2*(N/(B*Q))*S.card := by
  rw [shortPairs_card S hQ hB]
  have h := sum_le_sum (s:=range (N/(B*Q))) fun i _ =>
    card_le_card (filter_subset (fun a => a+Q*(i+1)∈S ∧ a+2*(Q*(i+1))∈S) S)
  simp only [sum_const,card_range,nsmul_eq_mul] at h
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ h

/-- Equality includes the integer endpoint correction and both orientations. -/
theorem full_exact_count (N : ℕ) {Q B : ℕ} (hQ : 0<Q) (hB : 2≤B) :
    let K := N/(B*Q)
    (shortPairs (Icc 1 N) Q B N).card+2*Q*K*(K+1)=2*K*N := by
  let K := N/(B*Q)
  have hb : 0<B := by omega
  have hK : B*Q*K≤N := Nat.mul_div_le ..
  have hstep (e) (he : e∈range K) : 2*(Q*(e+1))≤N := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_right Q hB) (show e+1≤K from mem_range.mp he)
    nlinarith only [hh,hK]
  have hh (e) (he : e∈range K) :
      (starts (Icc 1 N) (Q*(e+1))).card + 2*Q*(e+1)=N := by
    rw [starts_full]; simp; rw [mul_assoc]; exact Nat.sub_add_cancel (hstep e he)
  have hsum := sum_congr (s₁:=range K) rfl hh
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
  have htri (k : ℕ) : 2*(∑ e ∈ range k, (e+1))=k*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,mul_add,ih]
      ring
  have ht := congrArg (fun z : ℕ => 2*Q*z) (htri K)
  change (shortPairs (Icc 1 N) Q B N).card+2*Q*K*(K+1)=2*K*N
  rw [shortPairs_card _ hQ hb]
  change 2*(∑ e ∈ range K, (starts (Icc 1 N) (Q*(e+1))).card)+2*Q*K*(K+1)=2*K*N
  change 2*Q*(2*∑ e ∈ range K, (e+1))=2*Q*(K*(K+1)) at ht
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at ht
  nlinarith only [hsum,ht]

end Erdos142Ambient

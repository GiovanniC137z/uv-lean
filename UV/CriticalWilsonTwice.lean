import UV.CriticalWilsonBound

/-! Two derivatives with no loss in the leading coefficient of the exponential bound. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane
variable {I:Type} [DecidableEq I]

variable {f:ℝ→TraceKernel I} {H B D E S:ℝ}

omit [DecidableEq I] in
theorem Envelope.degree_two (h:Envelope f H B D E) (x:ℝ)
    (hs:0<S) (hd:D≤S) (he:(2+B)*E≤S^2)
    {z:ℂ} (hz:‖z‖=S⁻¹):
    ‖(sourceTaylor f x 2 z).2‖^2≤H+7:=by
  let A:=(f x).2+z • (deriv f x).2
  let W:=(2:ℂ)⁻¹*z^2
  let R:= W • (iteratedDeriv 2 f x).2
  have d : (sourceTaylor f x 2 z).2 = A + R:=by
    simp only [sourceTaylor, Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      Nat.factorial_zero, Nat.factorial_one,Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      inv_one, one_mul, pow_zero,pow_one,one_smul,iteratedDeriv_zero,iteratedDeriv_one]
    rfl
  rw [d]
  have l:=h.tangent_bound x hs hd he hz
  have ep:0≤E:=(norm_nonneg _).trans (h.second x)
  have bp:0≤B:=(norm_nonneg _).trans (h.length x)
  have w:‖W‖≤(S⁻¹)^2:=by
    unfold W
    rw [norm_mul,norm_inv,norm_pow,hz]
    apply mul_le_of_le_one_left (by positivity)
    norm_num
  have r:‖R‖≤(S⁻¹)^2*E:=by
    unfold R
    rw [norm_smul]
    exact mul_le_mul w ((norm_snd_le _).trans (h.second x)) (norm_nonneg _) (by positivity)
  have p:(1+(B+1))*‖A-(A+R)‖≤1:=by
    rw [show A-(A+R)= -R by abel,norm_neg,show (1+(B+1))=2+B by ring]
    apply (mul_le_mul_of_nonneg_left r (by positivity:0≤2+B)).trans
    rw [mul_comm _ E,←mul_assoc,inv_pow,←div_eq_mul_inv,div_le_one (by positivity)]
    exact he
  exact (perturb l.1 l.2 p).trans_eq (by ring)

theorem Envelope.twice (h:Envelope f H B D E) (x:ℝ) (n:ℕ) (hn:n≤2)
    (hs:0<S) (hd:D≤S) (he:(2+B)*E≤S^2):
    ‖iteratedDeriv n (restoredHS ∘ f) x‖≤(n.factorial:ℝ)*S^n*exp ((H+7)/2):=by
  apply circle_bound h.smooth x n hs
  intro z hz
  rw [restoredHS,(h.trace x n z).1,Complex.exp_zero,one_mul]
  apply (hs_det_bound _).trans (exp_le_exp.mpr (div_le_div_of_nonneg_right _ (by norm_num)))
  interval_cases n
  · simpa [sourceTaylor] using (show ‖(f x).2‖^2≤H+7 by linarith only [h.square x])
  · have u:= (h.tangent_bound x hs hd he hz).2
    apply le_trans _ (show H+4≤H+7 by linarith)
    simpa [sourceTaylor,Finset.sum_range_succ] using u
  · exact h.degree_two x hs hd he hz


end UV.CriticalWilson

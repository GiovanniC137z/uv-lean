import UV.ClosedReturnHistory

/-! Two opposite lifts of the same spatial chord at separated Euclidean
times. The cross covariance retains the time factor for each torus mode. -/
noncomputable section
namespace UV.ClosedReturn
open MeasureTheory Real Set UV.SectorPlane UV.NeutralTipMaxwell
open scoped RealInnerProductSpace

/-- The reverse segment starts at the other endpoint. Its Fourier phase
exactly cancels the phase gained by reversing the affine parametrization. -/
theorem segment_reversal (v : ℝ) :
    Complex.exp (Complex.I*(v:ℂ)) * segment (-v) = segment v := by
  unfold UV.NeutralTipMaxwell.segment
  rw [← intervalIntegral.integral_const_mul]
  let f := fun t : ℝ => Complex.exp (Complex.I*(v:ℂ)*(t:ℂ))
  have flip := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) f 1
  simp only [sub_self,sub_zero] at flip
  rw [←flip]
  apply intervalIntegral.integral_congr
  intro t _
  unfold f
  dsimp only
  rw [←Complex.exp_add]
  congr 1; push_cast; ring

private theorem reverse_variance (δ : Fin 3 → ℝ) (V u : ℝ) (z : Spatial) :
    variance δ V u (-z) = variance δ V u z := by
  have seg (v : ℝ) := congrArg norm (segment_reversal v)
  simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.ofReal_re,zero_mul,
    Complex.I_im,Complex.ofReal_im,mul_zero,sub_zero,exp_zero,one_mul] at seg
  simp only [variance,transverseTerm,transverse,map_neg,norm_neg,inner_neg_right,seg]

private def midDepth (r u τ : ℝ) := (r+u+τ)/2

private theorem weight_bounds (δ : Fin 3 → ℝ) (r u τ : ℝ) (ht : 0≤τ) (k : OrderedHopWinding) :
    2*weight δ (midDepth r u τ) k ≤ weight δ r k+weight δ u k ∧
    2*weight δ (midDepth r u τ) k ≤ weight δ r k/2+2*weight δ u k := by
  by_cases hk : k=0
  · simp [weight,hk]
  let p := ‖orderedTorusMomentum δ k‖
  let A := exp (-r*p)
  let B := exp (-u*p)
  have form (t : ℝ) : weight δ t k = exp (-t*p)^2 * p⁻¹ := by
    simp only [weight,if_neg hk,div_eq_mul_inv,←exp_nat_mul]
    congr 2; dsimp [p]; ring
  have cross : weight δ (midDepth r u τ) k = (A*B*exp (-τ*p))*p⁻¹ := by
    simp only [weight,if_neg hk,div_eq_mul_inv,A,B,←exp_add]
    congr 2; dsimp [p,midDepth]; ring
  have dec : A*B*exp (-τ*p) ≤ A*B :=
    mul_le_of_le_one_right (by dsimp [A,B]; positivity) (exp_le_one_iff.mpr (by dsimp [p]; nlinarith [mul_nonneg ht (norm_nonneg (orderedTorusMomentum δ k))]))
  rw [cross,form r,form u]
  have pinv : 0≤p⁻¹ := by dsimp [p]; positivity
  have h₁ := mul_le_mul_of_nonneg_right (show 2*(A*B*exp (-τ*p))≤A^2+B^2 by nlinarith [sq_nonneg (A-B)]) pinv
  have h₂ := mul_le_mul_of_nonneg_right (show 2*(A*B*exp (-τ*p))≤A^2/2+2*B^2 by nlinarith [sq_nonneg (A-2*B)]) pinv
  constructor <;> change _ ≤ _ <;> dsimp [A,B] at h₁ h₂ <;> linarith only [h₁,h₂]

/-- Half the variance of the oriented return after the free transverse
Fourier contraction. The shifts r,u give two readouts and τ is the
separation of the two hops. -/
def returnHalfVariance (d r u τ : ℝ) (z : Spatial) :=
  let δ := fun _ : Fin 3 => d
  let V := (2*π/d)^3
  (variance δ V r z + variance δ V u (-z) -
    2*variance δ V (midDepth r u τ) z)/2

theorem fourier_variance_bounds {d r u τ : ℝ} (hd : 0<d) (hr : 0<r) (hu : 0<u) (ht : 0≤τ)
    (z : Spatial) :
    0 ≤ returnHalfVariance d r u τ z ∧
      (variance (fun _ => d) ((2*π/d)^3) r z/2 - variance (fun _ => d) ((2*π/d)^3) u (-z))/2 ≤
        returnHalfVariance d r u τ z := by
  let δ := fun _ : Fin 3 => d
  let V := (2*π/d)^3
  have hv : 0<V := by dsimp [V]; positivity
  have sm (x : ℝ) (h : 0<x) := (torus_projection_identity hd (δ:=δ) (fun _ => le_rfl) h hv z).2.1
  let mid := midDepth r u τ
  have hm : 0<mid := by dsimp [mid,midDepth]; positivity
  have est (k) := weight_bounds δ r u τ ht k
  have cmp (k) : 2*transverseTerm δ mid z k ≤ transverseTerm δ r z k+transverseTerm δ u z k ∧
      2*transverseTerm δ mid z k ≤ (1/2)*transverseTerm δ r z k+2*transverseTerm δ u z k := by
    let f := ‖transverse (orderedTorusMomentum δ k) z‖^2 * ‖segment ⟪orderedTorusMomentum δ k,z⟫‖^2
    have f0 : 0≤f := by dsimp [f]; positivity
    have A := mul_le_mul_of_nonneg_right (est k).1 f0
    have B := mul_le_mul_of_nonneg_right (est k).2 f0
    dsimp only [transverseTerm]; dsimp [f] at A B
    constructor <;> linarith only [A,B]
  have s₁ := ((sm mid hm).mul_left 2).tsum_le_tsum (fun k => (cmp k).1) ((sm r hr).add (sm u hu))
  have s₂ := ((sm mid hm).mul_left 2).tsum_le_tsum (fun k => (cmp k).2) (((sm r hr).mul_left (1/2)).add ((sm u hu).mul_left 2))
  simp only [tsum_mul_left,(sm r hr).tsum_add (sm u hu),((sm r hr).mul_left (1/2)).tsum_add ((sm u hu).mul_left 2)] at s₁ s₂
  let A := variance δ V r z
  let B := variance δ V u z
  let C := variance δ V mid z
  have c₁ : 2*C ≤ A+B := by
    simpa only [A,B,C,variance,add_div,mul_div_assoc] using
      div_le_div_of_nonneg_right s₁ (show 0≤2*V by positivity)
  have c₂ : 2*C ≤ (1/2)*A+2*B := by
    simpa only [A,B,C,variance,add_div,mul_div_assoc] using
      div_le_div_of_nonneg_right s₂ (show 0≤2*V by positivity)
  dsimp only [returnHalfVariance]
  simp only [reverse_variance]
  change 0≤(A+B-2*C)/2 ∧ (A/2-B)/2≤(A+B-2*C)/2
  constructor <;> linarith

end UV.ClosedReturn

import UV.ClosedReturnFourier

/-! Upper bound for the contractible return of the angular-switched pair.
The two-time Fourier contraction is kept intact at each nonzero spatial mode. -/
noncomputable section
namespace UV.ClosedReturn
open Real UV.NeutralTipMaxwell UV.SectorPlane
open scoped RealInnerProductSpace
open private midDepth reverse_variance from UV.ClosedReturnFourier

private theorem gap_ordered {r u p : ℝ} (order : r≤u) (hp : 0≤p) :
    |exp (-r*p)-exp (-u*p)| ≤ (u-r)*p*exp (-r*p) := by
  have s : 0≤(u-r)*p := mul_nonneg (sub_nonneg.mpr order) hp
  have factor : exp (-u*p) = exp (-r*p)*exp (-((u-r)*p)) := by
    rw [←exp_add]; congr 1; ring
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))),factor]
  have h := add_one_le_exp (-((u-r)*p))
  nlinarith only [mul_le_mul_of_nonneg_left h (exp_pos (-r*p)).le]

private theorem gap_sq {r u b p : ℝ} (br : b≤r) (bu : b≤u) (hp : 0≤p) :
    (exp (-r*p)-exp (-u*p))^2 ≤ (r-u)^2*p^2*exp (-(2*b*p)) := by
  have bound : |exp (-r*p)-exp (-u*p)| ≤ |r-u| *p*exp (-b*p) := by
    rcases le_total r u with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      exact (gap_ordered h hp).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by nlinarith)) (mul_nonneg (sub_nonneg.mpr h) hp))
    · rw [abs_sub_comm (exp _) _,abs_of_nonneg (sub_nonneg.mpr h)]
      exact (gap_ordered h hp).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by nlinarith)) (mul_nonneg (sub_nonneg.mpr h) hp))
  have sq := pow_le_pow_left₀ (abs_nonneg _) bound 2
  simp only [sq_abs,mul_pow,←exp_nat_mul] at sq
  convert sq using 2
  push_cast
  ring_nf

private theorem gaussian_budget {b p : ℝ} (hb : 0<b) (hp : 0≤p) :
    p^2*exp (-(2*b*p)) ≤ 2/b^2*exp (-b*p) ∧
    p*exp (-(2*b*p)) ≤ 1/b*exp (-b*p) := by
  have fac : exp (b*p)*exp (-(2*b*p))=exp (-b*p) := by rw [←exp_add]; congr 1; ring
  have h := pow_div_factorial_le_exp (b*p) (mul_nonneg hb.le hp) 2
  norm_num at h
  have h₂ := mul_le_mul_of_nonneg_right h (exp_pos (-(2*b*p))).le
  have h₁ := mul_le_mul_of_nonneg_right (show b*p ≤ exp (b*p) by linarith [add_one_le_exp (b*p)]) (exp_pos (-(2*b*p))).le
  rw [fac] at h₂ h₁
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hb)]; linarith only [h₂]
  · rw [div_mul_eq_mul_div,le_div_iff₀ hb]; linarith only [h₁]

private theorem mode_decay {r u b τ p : ℝ} (hb : 0<b) (br : b≤r) (bu : b≤u) (ht : 0≤τ) (hp : 0≤p) :
    exp (-(2*r*p))+exp (-(2*u*p))-2*exp (-((r+u+τ)*p)) ≤
      2*((r-u)^2/b^2+τ/b)*exp (-b*p) := by
  let A := exp (-r*p)
  let B := exp (-u*p)
  let R := exp (-τ*p)
  have time : 1-R ≤ τ*p := by dsimp [R]; linarith [add_one_le_exp (-τ*p)]
  have ar : A*B≤exp (-(2*b*p)) := by
    dsimp [A,B]; rw [←exp_add,exp_le_exp]; nlinarith
  have tb := (mul_le_mul_of_nonneg_left time (by positivity : 0≤A*B)).trans
    (mul_le_mul_of_nonneg_right ar (mul_nonneg ht hp))
  have decomp : exp (-(2*r*p))+exp (-(2*u*p))-2*exp (-((r+u+τ)*p)) =
      (A-B)^2+2*(A*B*(1-R)) := by
    have ha : A^2=exp (-(2*r*p)) := by dsimp [A]; rw [←exp_nat_mul]; congr 1; push_cast; ring
    have hu : B^2=exp (-(2*u*p)) := by dsimp [B]; rw [←exp_nat_mul]; congr 1; push_cast; ring
    have hc : A*B*R=exp (-((r+u+τ)*p)) := by dsimp [A,B,R]; rw [←exp_add,←exp_add]; congr 1; ring
    rw [←ha,←hu,←hc]; ring
  rw [decomp]
  have gg := gap_sq br bu hp
  change (A-B)^2 ≤ _ at gg
  obtain ⟨sq,lin⟩ := gaussian_budget hb hp
  have s := mul_le_mul_of_nonneg_left sq (sq_nonneg (r-u))
  have t := mul_le_mul_of_nonneg_left lin ht
  calc
    _ ≤ (r-u)^2*(p^2*exp (-(2*b*p))) + 2*(τ*(p*exp (-(2*b*p)))) := by linarith only [gg,tb]
    _ ≤ (r-u)^2*(2/b^2*exp (-b*p)) + 2*(τ*(1/b*exp (-b*p))) := by linarith only [s,t]
    _ = _ := by ring

/-- On the fixed cubic torus the complete transverse half-variance of
opposite lifts costs a squared depth difference and one power of the time
separation. Both vanish at coincident visits. -/
theorem switched_return_variance {d : ℝ} (hd : 0<d) :
    ∃ C>0, ∀ {r u b τ : ℝ}, 0<b → b≤1 → b≤r → b≤u → 0≤τ → ∀ z : Spatial,
      returnHalfVariance d r u τ z ≤ C*‖z‖^2*((r-u)^2/b^4+τ/b^3) := by
  let V := (2*π/d)^3
  let δ := fun _ : Fin 3 => d
  let C := (26/d)*(exp (2*d)/(2*d)^2)/(2*V)
  have hv : 0<V := by dsimp [V]; positivity
  have hc : 0<C := by dsimp [C]; positivity
  refine ⟨4*C,by positivity,?_⟩
  intro r u b τ hb cap br bu ht z
  let mid := midDepth r u τ
  have hr := hb.trans_le br
  have hu := hb.trans_le bu
  have hm : 0<mid := by dsimp [mid,midDepth]; positivity
  let F := 2*((r-u)^2/b^2+τ/b)
  have cmp (k : OrderedHopWinding) : transverseTerm δ r z k + transverseTerm δ u z k -
      2*transverseTerm δ mid z k ≤ F*transverseTerm δ (b/2) z k := by
    by_cases hz : k=0
    · simp [hz,transverseTerm,weight]
    let p := ‖orderedTorusMomentum δ k‖
    let f := ‖transverse (orderedTorusMomentum δ k) z‖^2*‖segment ⟪orderedTorusMomentum δ k,z⟫‖^2
    have repr (v : ℝ) : transverseTerm δ v z k = exp (-(2*v*p))*(p⁻¹*f) := by
      simp only [transverseTerm,weight,if_neg hz,p,f,div_eq_mul_inv]; ring
    simp only [repr]
    have h := mul_le_mul_of_nonneg_right (mode_decay hb br bu ht (norm_nonneg (orderedTorusMomentum δ k)))
      (show 0≤p⁻¹*f by dsimp [p,f]; positivity)
    dsimp only [F,mid,midDepth]
    convert h using 1 <;> dsimp only [p] <;> ring_nf
  have sm (v : ℝ) (pos : 0<v) := (torus_projection_identity (δ:=δ) hd (fun _ => le_rfl) pos hv z).2.1
  have bd := (((sm r hr).add (sm u hu)).sub ((sm mid hm).mul_left 2)).tsum_le_tsum cmp ((sm _ (half_pos hb)).mul_left F)
  rw [((sm r hr).add (sm u hu)).tsum_sub ((sm mid hm).mul_left 2),(sm r hr).tsum_add (sm u hu),tsum_mul_left,tsum_mul_left] at bd
  have var : returnHalfVariance d r u τ z ≤ F/2*variance δ V (b/2) z := by
    dsimp only [returnHalfVariance]
    rw [reverse_variance]
    simp only [variance]
    dsimp only [mid] at bd
    change (_/(2*V)+_/(2*V)-2*(_/(2*V)))/2 ≤ _
    field_simp
    linarith only [bd]
  have long := (long_chord_bound (δ:=δ) hd (fun _ => le_rfl) hv (half_pos hb) (by linarith : b/2≤1) z).2
  have fpos : 0≤F/2 := by dsimp [F]; positivity
  refine var.trans ((mul_le_mul_of_nonneg_left long fpos).trans ?_)
  change F/2*(C*(b/2)⁻¹^2*‖z‖^2) ≤ _
  dsimp only [F]
  apply le_of_eq; field_simp; ring

end UV.ClosedReturn

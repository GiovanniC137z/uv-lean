import UV.ChordFinishMarked

/-! Differentiation in the real charge on the individual lifted chord,
before the complete spin and momentum sum. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.SectorPlane.WilsonKernel
open scoped ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {d m : ℝ}

open scoped RealInnerProductSpace

structure Background where
  A : V → V
  ha : ContDiff ℝ ∞ A
  σ : ℝ
  hs : σ∈Ioc (0:ℝ) 1
  R : ℝ
  hr : 1≤R
  hb : ∀ k : ℕ, k ≤ 6 → ∀ z, ‖iteratedFDeriv ℝ k A z‖ ≤ R

variable (b : Background)
def scale (K : ℝ) := b.R + ‖K‖ + (b.σ^2)⁻¹

theorem scale_one (K : ℝ) : 1≤scale b K :=
  b.hr.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))

def data (K e : ℝ) (he : ‖e‖≤K) : Data where
  A := b.A
  ha := b.ha
  σ := b.σ
  hs := b.hs
  e := e
  R := scale b K
  hr := scale_one b K
  he := by
    unfold scale
    linarith [b.hr,Real.le_norm_self K,inv_nonneg.mpr (sq_nonneg b.σ)]
  hw := le_add_of_nonneg_left (add_nonneg (zero_le_one.trans b.hr) (norm_nonneg _))
  hb k hk z := (b.hb k hk z).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (le_add_of_nonneg_right (by positivity)))

def cost (n : ℕ) (i j : Fin 4) := (marked_bound n i j).choose

theorem bound (n : ℕ) (i j : Fin 4) (K e : ℝ) (he : ‖e‖≤K) (x q : V) :
    ‖fourierMark n b.σ e b.A x q i j‖ ≤ cost n i j * scale b K^(n+15) * normalPacketWeight q :=
  (marked_bound n i j).choose_spec.2 (data b K e he) x q

theorem cost_pos (n : ℕ) (i j : Fin 4) : 0 ≤ cost n i j := (marked_bound n i j).choose_spec.1

theorem marker_cont (n : ℕ) (e : ℝ) (i j : Fin 4) :
    Continuous (fun p : V × V => marked n b.σ e b.A p.1 p.2 i j) := by
  have c := b.ha.continuous
  have h : Continuous (fun p : V × V => line b.A p.1 p.2) := by
    unfold line
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry; fun_prop
  have hc := chord_continuous e c
  simp only [marked,liftedEntry,spinKernel,Matrix.smul_apply,diracSlash,Matrix.sum_apply]
  unfold density wilsonHeatWindow; fun_prop

theorem fourier_meas (n : ℕ) (e : ℝ) (q : V) (i j : Fin 4) :
    Measurable (fun x => fourierMark n b.σ e b.A x q i j) :=
  ((((show Continuous (phase q) by unfold phase; fun_prop).comp continuous_snd).mul
    (marker_cont b n e i j)).stronglyMeasurable.integral_prod_right').measurable

theorem marker_bound (n : ℕ) (e : ℝ) (x q z : V) (i j : Fin 4) :
    ‖phase q z*marked n b.σ e b.A x z i j‖ ≤ b.R^n*(‖z‖^n*‖spinKernel b.σ z‖) := by
  have h : |line b.A x z|≤b.R*‖z‖ := by
    have g := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
      (f:=fun t => ⟪z,b.A (x+t • z)⟫) (C:=‖z‖*b.R) (fun t _ => by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
          (by simpa using b.hb 0 (by decide) (x+t • z)) (norm_nonneg _)))
    simpa only [line,Real.norm_eq_abs,sub_zero,abs_one,mul_one,one_mul,mul_comm] using g
  rw [marked,liftedEntry,norm_mul,phase_norm,one_mul,norm_mul,norm_mul,chordPhase_norm,one_mul,norm_pow,
    norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,←mul_assoc,←mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h _) (wilson_matrix_entry_le_opnorm ..)
    (norm_nonneg _) ((pow_nonneg ((abs_nonneg _).trans h) _))

set_option maxHeartbeats 260000 in
theorem fourier_deriv (n : ℕ) (e : ℝ) (x q : V) (i j : Fin 4) :
    HasDerivAt (fun t => fourierMark n b.σ t b.A x q i j)
      (fourierMark (n+1) b.σ e b.A x q i j) e := by
  let F := fun (j' : ℕ) (a : ℝ) (z : V) => phase q z*marked j' b.σ a b.A x z i j
  have cm (k : ℕ) (t : ℝ) : Continuous (F k t) := by
    have m := (marker_cont b k t i j).comp (show Continuous (fun z : V => (x,z)) by fun_prop)
    have w : Continuous (phase q) := by unfold phase; fun_prop
    have v := w.mul m
    exact v
  have hi (k : ℕ) := (spin_moment b.hs.1 k).const_mul (b.R^k)
  have fi k t : Integrable (F k t) := (hi k).mono' (cm k t).aestronglyMeasurable
    (ae_of_all _ fun z => marker_bound b k t x q z i j)
  have d z t : HasDerivAt (fun a => F n a z) (F (n+1) t z) t := by
    let L := line b.A x z
    have hh := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).mul_const L)).mul_const Complex.I).cexp
    have dh := (((hh.mul_const (spinKernel b.σ z i j)).const_mul ((L*Complex.I)^n)).const_mul (phase q z))
    convert dh using 1
    simp only [F,marked,liftedEntry,chordPhase,L,line,Complex.ofRealCLM_apply,one_mul,Function.comp_apply,pow_succ]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume) (x₀:=e)
    (F:=F n) (F':=F (n+1)) (bound:=fun z => b.R^(n+1)*(‖z‖^(n+1)*‖spinKernel b.σ z‖))
    (by norm_num : (0:ℝ)<1) (Eventually.of_forall fun t => (cm n t).aestronglyMeasurable) (fi n e)
    (cm (n+1) e).aestronglyMeasurable (ae_of_all _ fun z t _ => marker_bound b _ t x q z i j) (hi _)
    (ae_of_all _ fun z t _ => d z t)).2

theorem remainder (f g h : ℝ → ℂ) (d : ∀ t, HasDerivAt f (g t) t) (d' : ∀ t, HasDerivAt g (h t) t)
    {e a C : ℝ} (ha : ‖a‖ ≤ 1) (hc : 0≤C) (bh : ∀ t, ‖t‖ ≤ ‖e‖+1 → ‖h t‖≤C) :
    ‖f (e+a)-f e-a • g e‖ ≤ C*‖a‖^2 := by
  let S := Metric.closedBall e ‖a‖
  have cv : Convex ℝ S := convex_closedBall ..
  have mem : e∈S := Metric.mem_closedBall_self (norm_nonneg _)
  have em : e+a∈S := by simp [S,Metric.mem_closedBall,dist_eq_norm]
  have bh' t (ht : t∈S) : ‖h t‖≤C := by
    apply bh t
    rw [show S = Metric.closedBall e ‖a‖ from rfl,Metric.mem_closedBall,dist_eq_norm] at ht
    linarith [norm_sub_norm_le t e]
  have bg t (ht : t∈S) : ‖g t-g e‖ ≤ C*‖a‖ :=
    (cv.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z _ => (d' z).hasDerivWithinAt) bh' mem ht).trans
      (mul_le_mul_of_nonneg_left (by simpa [S,Metric.mem_closedBall,dist_eq_norm] using ht) hc)
  let F := fun t => f t-t • g e
  have DF t : HasDerivAt F (g t-g e) t := by
    simpa [F] using (d t).sub ((hasDerivAt_id' t).smul_const (g e))
  have H := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (DF t).hasDerivWithinAt) bg mem em
  rwa [add_sub_cancel_left,show F (e+a)-F e=f (e+a)-f e-a • g e by unfold F; rw [add_smul]; abel,
    mul_assoc,←pow_two] at H

end UV.RelativeSoft.Chord

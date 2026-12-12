import UV.CTOpenMeasurable
import UV.ContinueTwoBandGradedGaugeMode

/-! Derivatives at both external ends after the temporal gauge change.
The primitive is a real Fourier mode on the locked carrier plane.
Its sign reverses at the adjoint insertion. -/
noncomputable section
open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology ComplexInnerProductSpace

namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ


theorem ct_exp_linear (L : P →L[ℝ] ℂ) (us : List P) (x : P) :
    ctJet us (fun y => Complex.exp (L y)) x =
      Complex.exp (L x) * (us.map L).prod := by
  induction us generalizing x with
  | nil => simp [ctJet]
  | cons u us ih =>
    rw [ctJet]
    simp only [ih]
    have hl : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
    have hd : HasDerivAt (fun t : ℝ => L (x+t • u)) (L u) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 hl
    simpa only [zero_smul,add_zero,List.map_cons,List.prod_cons,mul_assoc] using
      (hd.cexp.mul_const (us.map L).prod).deriv

theorem ct_phase_jets (L : Q → P →L[ℝ] ℂ) (hL : ∀ u, CTBound (fun s => L s u))
    (us : List P) : CTBound (fun s => ctJet us (fun y => Complex.exp (L s y)) 0) := by
  simp only [ct_exp_linear,map_zero,Complex.exp_zero,one_mul]
  induction us with
  | nil => exact .const _
  | cons u us ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (hL u).mul ih

namespace GradedGaugeCutoff
variable {v : ℝ} (c : GradedGaugeCutoff v)

def measuredFunctional (a ν : ℝ) (p : Spatial) (x : ThinCurrentPlane) (z : P →L[ℝ] ℂ) :
    P →L[ℝ] ℂ :=
  let k := -Complex.I*(c.theta ν/ν:ℝ)*(Real.exp (-(a*‖p‖)):ℝ)
  let w := thinPlaneWave (thinSpatialPoint ν p) x
  Complex.I • (Complex.ofRealCLM.comp (Complex.reCLM.comp ((w*k) • z)))

theorem measuredFunctional_apply (a ν : ℝ) (p : Spatial) (x : ThinCurrentPlane) (z : P →L[ℝ] ℂ) (y : P) :
    c.measuredFunctional a ν p x z y = Complex.I*(c.measuredMode a ν p (z y) x:ℂ) := by
  simp only [measuredFunctional,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply,Complex.ofRealCLM_apply,smul_eq_mul,measuredMode]
  rw [mul_assoc (thinPlaneWave _ _),mul_comm (thinPlaneWave _ _)]

theorem measured_bound (hv : 0<v) {a : ℝ} (ha : 0<a)
    {ν : Q → ℝ} (hn : Measurable ν) {p : Q → Spatial} (hp : Measurable p)
    (x : ThinCurrentPlane) (z : P →L[ℝ] ℂ) (y : P) :
    CTBound (fun s => c.measuredFunctional a (ν s) (p s) x z y) := by
  simp only [measuredFunctional_apply]
  have chart : Continuous (fun q : ℝ × Spatial => thinSpatialPoint q.1 q.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (PiLp.continuous_apply 2 _ j).comp continuous_snd
  have wave : Continuous (fun q : ℝ × Spatial => thinPlaneWave (thinSpatialPoint q.1 q.2) x) := by
    unfold thinPlaneWave
    fun_prop
  constructor
  · have hw := wave.measurable.comp (hn.prodMk hp)
    have ht := c.smooth.continuous.measurable.comp hn
    unfold measuredMode
    change Measurable (fun s => Complex.I * (((-Complex.I*(c.theta (ν s)/ν s:ℝ)*
      (Real.exp (-(a*‖p s‖)):ℝ)*z y) * thinPlaneWave (thinSpatialPoint (ν s) (p s)) x).re:ℂ))
    fun_prop
  · refine ⟨v⁻¹*‖z y‖,fun s => ?_⟩
    have hν : |c.theta (ν s)/ν s| ≤ v⁻¹ := by
      by_cases h : |ν s| ≤ v
      · rw [c.low (ν s) h,zero_div,abs_zero]
        positivity
      rw [abs_div,abs_of_nonneg (c.range _).1]
      exact (div_le_div₀ zero_le_one (c.range _).2 hv (le_of_not_ge h)).trans_eq (one_div v)
    have hw : ‖thinPlaneWave (thinSpatialPoint (ν s) (p s)) x‖ = 1 := by
      simp [thinPlaneWave,Complex.norm_exp]
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,measuredMode]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,hw,mul_one,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (mul_nonneg ha.le (norm_nonneg _))))).trans hν)
      (norm_nonneg _)

end GradedGaugeCutoff
end UV.SectorPlane

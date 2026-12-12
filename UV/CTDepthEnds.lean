import UV.CTOpenGraph
import UV.CTRootedDepthContact

/-! At each internal scalar end the signed temporal primitive and the
harmonic damping already occur in the photon-line value. Strip them
from the vertex once and keep the opposite external phases. -/
noncomputable section
open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology ComplexInnerProductSpace

namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

namespace CTEnds

def reducedMode (ν : ℝ) (p : Spatial) (x : ThinCurrentPlane) (z : P →L[ℝ] ℂ) : P →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (Complex.reCLM.comp
    ((thinPlaneWave (thinSpatialPoint ν p) x * -Complex.I) • z)))

theorem split_mode {v : ℝ} (c : GradedGaugeCutoff v) (a ν : ℝ) (p : Spatial)
    (x : ThinCurrentPlane) (z : P →L[ℝ] ℂ) (y : P) :
    c.measuredFunctional a ν p x z y =
      ((Real.exp (-(a*‖p‖))*(c.theta ν/ν):ℝ):ℂ)*reducedMode ν p x z y := by
  let k := Real.exp (-(a*‖p‖))*(c.theta ν/ν)
  have h : thinPlaneWave (thinSpatialPoint ν p) x *
      (-Complex.I*(c.theta ν/ν:ℝ)*(Real.exp (-(a*‖p‖)):ℝ))*z y =
      (k:ℂ)*(thinPlaneWave (thinSpatialPoint ν p) x * -Complex.I*z y) := by
    unfold k
    rw [Complex.ofReal_mul]
    ring
  simp only [GradedGaugeCutoff.measuredFunctional,reducedMode,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,Complex.reCLM_apply,Complex.ofRealCLM_apply,smul_eq_mul,h,
    Complex.ofReal_mul]
  simp only [Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,zero_mul,sub_zero]
  unfold k
  push_cast
  ring

private theorem reduced_mode_bound {ν : Q → ℝ} (hn : Measurable ν) {p : Q → Spatial}
    (hp : Measurable p) (x : ThinCurrentPlane) (z : P →L[ℝ] ℂ) (y : P) :
    CTBound (fun s => reducedMode (ν s) (p s) x z y) := by
  have chart : Continuous (fun q : ℝ × Spatial => thinSpatialPoint q.1 q.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (PiLp.continuous_apply 2 _ j).comp continuous_snd
  have hc : Continuous (fun q : ℝ × Spatial => reducedMode q.1 q.2 x z y) := by
    simp only [reducedMode,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply,Complex.ofRealCLM_apply,smul_eq_mul,thinPlaneWave]
    fun_prop
  refine ⟨?_,‖z y‖,fun s => ?_⟩
  · simpa only [Function.comp_def] using hc.measurable.comp (hn.prodMk hp)
  simp only [reducedMode,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply,Complex.ofRealCLM_apply,smul_eq_mul,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  simp [thinPlaneWave,Complex.norm_exp]

variable (e : CTEnds Q P)
def reduced (s : Q) : P →L[ℝ] ℂ :=
  ∑ i, (reducedMode (e.frequency i s) (e.momentum i s) e.final (e.amplitude i) -
    reducedMode (e.frequency i s) (e.momentum i s) e.initial (e.amplitude i))

def reducedPhase (s : Q) (y : P) := Complex.exp (e.reduced s y)

theorem reduced_smooth (s : Q) : ContDiff ℝ ∞ (e.reducedPhase s) :=
  (e.reduced s).contDiff.cexp

theorem reduced_jets (us : List P) :
    CTBound (fun s => ctJet us (e.reducedPhase s) 0) := by
  apply ct_phase_jets
  intro y
  simp only [reduced,ContinuousLinearMap.sum_apply,sub_eq_add_neg]
  refine CTBound.sum Finset.univ (F:=fun i s =>
    reducedMode (e.frequency i s) (e.momentum i s) e.final (e.amplitude i) y +
      -reducedMode (e.frequency i s) (e.momentum i s) e.initial (e.amplitude i) y) ?_
  intro i
  exact (reduced_mode_bound (e.temporal i) (e.spatial i) _ _ _).add
    (reduced_mode_bound (e.temporal i) (e.spatial i) _ _ _).neg
end CTEnds

namespace CTAction
variable {M : GradedMatterModel ι} (A : CTAction M.rooted Q P K)

def openRow (e : CTExternal ι Q P K) :=
  A.fullShift.openAmplitude e.ends.reducedPhase e.root e.labels e.row e.column e.bra e.ket

theorem open_row_bound [Nonempty ι] (e : CTExternal ι Q P K) : CTBound (A.openRow e) :=
  A.fullShift.open_amplitude M.mass_pos measurable_const e.ends.reduced_jets
    e.measurable e.labels e.row e.column e.bra e.ket e.left e.right

end CTAction
end UV.SectorPlane

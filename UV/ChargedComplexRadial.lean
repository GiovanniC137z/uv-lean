import UV.ChargedFriedrichsInverse
import UV.ContinueCollarHSIdentity

/-! Complex radial Hilbert space of a fixed signed angular sector.
The conjugate component and the real component share the same
Dirichlet radial basis and the same self-adjoint energies. -/

noncomputable section
open MeasureTheory Set Filter UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure RadialL2)
open scoped InnerProductSpace Topology
namespace UV.ChargedBridge

def radialComplexLift : RealRadialL2 →L[ℝ] RadialL2 :=
  Complex.ofRealCLM.compLpL 2 radialMeasure

def radialRealPart : RadialL2 →L[ℝ] RealRadialL2 :=
  Complex.reCLM.compLpL 2 radialMeasure

def radialImagPart : RadialL2 →L[ℝ] RealRadialL2 :=
  Complex.imCLM.compLpL 2 radialMeasure

theorem radial_complex_decompose (f : RadialL2) :
    radialComplexLift (radialRealPart f) + Complex.I • radialComplexLift (radialImagPart f) = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (radialComplexLift (radialRealPart f))
      (Complex.I • radialComplexLift (radialImagPart f)),
    Lp.coeFn_smul Complex.I (radialComplexLift (radialImagPart f)),
    Complex.ofRealCLM.coeFn_compLpL (radialRealPart f),
    Complex.ofRealCLM.coeFn_compLpL (radialImagPart f),
    Complex.reCLM.coeFn_compLpL f, Complex.imCLM.coeFn_compLpL f] with r h1 h2 h3 h4 h5 h6
  simp only [Pi.add_apply] at h1
  rw [h1]
  change radialComplexLift (radialRealPart f) r + (Complex.I • radialComplexLift (radialImagPart f)) r = f r
  rw [h2]
  change radialComplexLift (radialRealPart f) r + Complex.I * radialComplexLift (radialImagPart f) r = f r
  change radialComplexLift (radialRealPart f) r = ((radialRealPart f r : ℝ) : ℂ) at h3
  change radialComplexLift (radialImagPart f) r = ((radialImagPart f r : ℝ) : ℂ) at h4
  change radialRealPart f r = (f r).re at h5
  change radialImagPart f r = (f r).im at h6
  rw [h3,h4,h5,h6,mul_comm,Complex.re_add_im]

theorem radial_complex_inner (u v : RealRadialL2) :
    inner ℂ (radialComplexLift u) (radialComplexLift v) = (inner ℝ u v : ℂ) := by
  rw [L2.inner_def,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL u,Complex.ofRealCLM.coeFn_compLpL v] with r hu hv
  change radialComplexLift u r = ((u r : ℝ) : ℂ) at hu
  change radialComplexLift v r = ((v r : ℝ) : ℂ) at hv
  rw [hu,hv]
  simp [RCLike.inner_apply]

theorem charged_complex_basis (J : AngularCharge) (b : ChargedBasis J) :
    ∃ B : HilbertBasis b.index ℂ RadialL2, ∀ i, B i = radialComplexLift (b.basis i) := by
  classical
  let v := fun i => radialComplexLift (b.basis i)
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i k
    rw [show inner ℂ (v i) (v k) = (inner ℝ (b.basis i) (b.basis k) : ℂ) from radial_complex_inner ..,
      (orthonormal_iff_ite.mp b.basis.orthonormal) i k]
    split <;> simp
  let S := (Submodule.span ℂ (range v)).topologicalClosure
  have hl (u : RealRadialL2) : radialComplexLift u ∈ S := by
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ((b.basis.hasSum_repr u).mapL radialComplexLift)
    refine Eventually.of_forall (fun s => S.sum_mem (fun i _ => ?_))
    rw [map_smul,RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact S.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩))
  have htop : ⊤ ≤ S := by
    intro f _
    rw [← radial_complex_decompose f]
    exact S.add_mem (hl _) (S.smul_mem _ (hl _))
  exact ⟨HilbertBasis.mk ho htop, fun i => congrFun (HilbertBasis.coe_mk ho htop) i⟩

/-- The complex Friedrichs basis has the classical radial mode density
used in each of the positive-time heat preparations. -/
theorem charged_complex_mode_density (J : AngularCharge) (b : ChargedBasis J) :
    ∃ B : HilbertBasis b.index ℂ RadialL2, (∀ i, B i = radialComplexLift (b.basis i)) ∧
      ∀ i, ∀ᵐ r ∂radialMeasure, ‖B i r‖^2 = b.u i r^2 := by
  obtain ⟨B,hB⟩ := charged_complex_basis J b
  refine ⟨B,hB,fun i => ?_⟩
  rw [hB i]
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (b.basis i),b.represents i] with r hr hu
  change radialComplexLift (b.basis i) r = ((b.basis i r : ℝ) : ℂ) at hr
  rw [hr,hu,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end UV.ChargedBridge

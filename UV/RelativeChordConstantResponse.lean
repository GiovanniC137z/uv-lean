import UV.RelativeChordConstantProduct

/-! Parity and finite-section differentiation of the ordinary determinant
along a constant external test in a genuine unit direction. -/
noncomputable section
namespace UV.RelativeSoft
open Filter Real UV.SectorPlane UV.HeatMaxwell UV.FurtherCurvatureShell UV.WilsonCharge
open Set

private theorem mode_neg (d : ℝ) (k : TorusMode) : boxMomentum d (-k) = -boxMomentum d k := by
  unfold boxMomentum
  rw [←smul_neg]
  congr 1
  ext i
  simp [ChargedDirichlet.modeVector]

private theorem density_parity (e m σ t : ℝ) (u : ConeUnitDirection) (p : EuclideanPlaneMomentum) :
    constantFieldDensity e m σ (-p) u (-t)=constantFieldDensity e m σ p u t := by
  have h z : softChord σ (-z) = -softChord σ z := by simp [softChord]
  have sh : -p + (e*(-t)) • u.val= -(p+(e*t) • u.val) := by rw [mul_neg,neg_smul,neg_add]
  have he : ∀ x y z : EuclideanPlaneMomentum,-x + -y - -z = -(x+y-z) := by intros; abel
  simp only [constantFieldDensity,sh,h,he,softLog,norm_neg]

/-- The real logarithm of the cutoff-free positive determinant is even
in the external amplitude. Momentum inversion includes the zero mode. -/
theorem relative_chord_constant_log_even (d e m σ : ℝ) (u : ConeUnitDirection) (t : ℝ) :
    (∑' k,constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u (-t)) =
      ∑' k,constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u t := by
  rw [←(Equiv.neg TorusMode).tsum_eq (fun k => constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u (-t))]
  exact tsum_congr fun k => by simp only [Equiv.neg_apply,mode_neg,map_neg,density_parity]

def constantSectionLog {d σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (e m : ℝ) (u : ConeUnitDirection)
    (S : Finset TorusMode) (t : ℝ) : ℝ :=
  log (1+spinCut (relativeSpinMatrix (cube hd) hs e m (continuous_const (y:=t • heatSectorCoordinates u.val))) S).det.re

private theorem section_log {d m σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (hm : 0<m)
    (e : ℝ) (u : ConeUnitDirection) (S : Finset TorusMode) :
    constantSectionLog hd hs e m u S = fun t => ∑ k∈S,constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u t := by
  funext t
  simp only [constantSectionLog,relative_chord_constant_section_value hd hs hm,Complex.ofReal_re,log_exp]

/-- Ordinary finite-section first variation vanishes for an inversion-stable
set of momenta. At second order every mode contributes both the two-vertex
term and the direct contact in the manuscript. -/
theorem relative_chord_constant_section_response {d m σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (hm : 0<m)
    (e : ℝ) (u : ConeUnitDirection) (S : Finset TorusMode) (symm : ∀ k∈S,-k∈S) :
    let p := fun k => heatSectorCoordinates.symm (boxMomentum d k)
    HasDerivAt (constantSectionLog hd hs e m u S) 0 0 ∧
    HasDerivAt (deriv (constantSectionLog hd hs e m u S))
      (∑ k∈S,e^2*(inner ℝ (softLogHessian m (p k) (softChordDifferential σ (p k) u.val))
        (softChordDifferential σ (p k) u.val)+inner ℝ (softLogGradient m (p k)) (softChordSecond σ (p k) u))) 0 := by
  intro p
  let F := fun (k : TorusMode) => constantFieldDensity e m σ (p k) u
  let L := fun t => ∑ k∈S,F k t
  have first t : HasDerivAt L (∑ k∈S,deriv (F k) t) t :=
    HasDerivAt.fun_sum (fun k _ => (constant_field_density_derivative e σ hm.ne' (p k) u t).differentiableAt.hasDerivAt)
  let E : S≃S := {
    toFun := fun k => ⟨-k.val,symm k k.property⟩
    invFun := fun k => ⟨-k.val,symm k k.property⟩
    left_inv := fun _ => Subtype.ext (neg_neg _)
    right_inv := fun _ => Subtype.ext (neg_neg _) }
  have evenL t : L (-t)=L t := by
    change (∑ k∈S,F k (-t))=∑ k∈S,F k t
    rw [←Finset.sum_coe_sort S (fun k => F k (-t)),←Finset.sum_coe_sort S (fun k => F k t),
      ←E.sum_comp (fun k : S => F k (-t))]
    apply Finset.sum_congr rfl
    intro k _
    change constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d (-k.val))) u (-t)=_
    rw [mode_neg,map_neg,density_parity]
  rw [section_log hd hs hm]
  change HasDerivAt L 0 0 ∧ HasDerivAt (deriv L) _ 0
  have reflected := (first (-(0:ℝ))).comp 0 (hasDerivAt_id (0:ℝ)).neg
  simp only [neg_zero,Function.comp_def,evenL,mul_neg,mul_one] at reflected
  have zero := (first 0).unique reflected
  refine ⟨(by convert first 0 using 1; linarith only [zero]),?_⟩
  rw [show deriv L=fun t => ∑ k∈S,deriv (F k) t from funext (fun t => (first t).deriv)]
  exact HasDerivAt.fun_sum (fun k _ => constant_field_density_second e σ hm.ne' (p k) u)

end UV.RelativeSoft

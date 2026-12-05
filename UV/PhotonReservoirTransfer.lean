import UV.PhotonReservoirMoments
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Positive photon spectral measure and the signed remainder of its
Stieltjes transform after matching total mass and the first two spectral moments. -/
noncomputable section
open MeasureTheory Set Filter
namespace UV.PhotonReservoir

def spectralLaw (μ : Measure ℝ) (g : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1+(1-g)*light μ) • Measure.dirac 0 +
  ENNReal.ofReal ((1-g)*heavy μ) • Measure.dirac (node μ) + ENNReal.ofReal g • μ

def continuum (μ : Measure ℝ) (X : ℝ) := ∫ s : ℝ,(X+s)⁻¹ ∂μ
def neutral (μ : Measure ℝ) (X : ℝ) := light μ/X+heavy μ/(X+node μ)
def photon (μ : Measure ℝ) (g X : ℝ) := X⁻¹+(1-g)*neutral μ X+g*continuum μ X
def relative (μ : Measure ℝ) (X : ℝ) := (continuum μ X-neutral μ X)/photon μ 0 X

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem resolvent_integrable (D : PairData μ) {X : ℝ} (hp : 0<X) :
    Integrable (fun s : ℝ => (X+s)⁻¹) μ := by
  apply (integrable_const (μ:=μ) X⁻¹).mono' (show Measurable (fun s : ℝ => (X+s)⁻¹) by fun_prop).aestronglyMeasurable
  filter_upwards [D.support_nonneg] with s hs
  rw [Real.norm_of_nonneg (inv_pos.mpr (by linarith)).le]
  exact inv_anti₀ hp (by linarith)

/-- Spectral representation of the measured transverse covariance, including
the permanent unit atom. The affine extension supplies its derivative at zero. -/
theorem photon_spectrum (D : PairData μ) {g X : ℝ} (hg : g∈Icc 0 1) (hx : 0<X) :
    (∫ s : ℝ,(X+s)⁻¹ ∂spectralLaw μ g)=photon μ g X ∧
    X⁻¹≤photon μ g X ∧
    HasDerivAt (fun t => photon μ t X) (continuum μ X-neutral μ X) g := by
  obtain ⟨bp,cp,zp,_⟩ := unique_reservoir D
  have left : 0≤(1-g)*light μ := mul_nonneg (sub_nonneg.mpr hg.2) zp
  have right : 0≤(1-g)*heavy μ := mul_nonneg (sub_nonneg.mpr hg.2) cp.le
  have hi (s a : ℝ) : Integrable (fun t : ℝ => (X+t)⁻¹) (ENNReal.ofReal a • Measure.dirac s) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hK := resolvent_integrable D hx
  constructor
  · rw [spectralLaw,integral_add_measure ((hi 0 _).add_measure (hi _ _)) (hK.smul_measure ENNReal.ofReal_ne_top),
      integral_add_measure (hi 0 _) (hi _ _)]
    simp only [integral_smul_measure,integral_dirac,add_zero,smul_eq_mul,
      ENNReal.toReal_ofReal (add_nonneg zero_le_one left),ENNReal.toReal_ofReal right,ENNReal.toReal_ofReal hg.1,
      photon,neutral,continuum,div_eq_mul_inv]
    ring
  · constructor
    · have pos : 0≤continuum μ X := integral_nonneg_of_ae (D.support_nonneg.mono fun s hs => inv_nonneg.mpr (by linarith))
      have pos' : 0≤neutral μ X := add_nonneg (div_nonneg zp hx.le) (div_nonneg cp.le (add_pos hx bp).le)
      exact le_add_of_nonneg_right (a:=X⁻¹+(1-g)*neutral μ X) (mul_nonneg hg.1 pos) |>.trans' (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hg.2) pos'))
    · convert ((((hasDerivAt_id g).const_sub 1).mul_const (neutral μ X)).const_add X⁻¹).add
        ((hasDerivAt_id g).mul_const (continuum μ X)) using 1
      ring

def defect (b X s : ℝ) := s*(s-b)^2/(X+s)

theorem defect_integrable (D : PairData μ) {X : ℝ} (hx : 0<X) (b : ℝ) :
    Integrable (defect b X) μ := by
  have hi : Integrable (fun s : ℝ => (s-b)^2) μ := by
    convert (D.integrable_second.sub (D.integrable_first.const_mul (2*b))).add (integrable_const (b^2)) using 1
    ext; simp only [Pi.add_apply,Pi.sub_apply]; ring
  apply hi.mono' (show Measurable (defect b X) by unfold defect; fun_prop).aestronglyMeasurable
  filter_upwards [D.support_nonneg] with s hs
  have h : 0<X+s := by linarith
  dsimp only [defect]
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hs (sq_nonneg _)) h.le)]
  exact (div_le_iff₀ h).mpr (by nlinarith only [mul_nonneg hx.le (sq_nonneg (s-b))])

/-- Hermite interpolation under the full continuum integral. The denominator
in the relative insertion is the actual free covariance of the same model. -/
theorem exact_remainder (D : PairData μ) {X : ℝ} (hx : 0<X) :
    photon μ 0 X * relative μ X =
      -(∫ s,defect (node μ) X s ∂μ)/(X*(X+node μ)^2) ∧ relative μ X≤0 := by
  let b := node μ
  have bp : 0<b := node_pos D
  have xp := add_pos hx bp
  let A := X*(X+b)^2
  have ap : 0<A := mul_pos hx (sq_pos_of_pos xp)
  have free := (inv_pos.mpr hx).trans_le (photon_spectrum D (g:=0) ⟨le_rfl,zero_le_one⟩ hx).2.1
  have interp : (fun s : ℝ => (X+s)⁻¹) =ᵐ[μ] fun s =>
      X⁻¹+(s^2-(X+2*b)*s)/A-defect b X s/A := by
    filter_upwards [D.support_nonneg] with s hs
    have xs : 0<X+s := by linarith
    dsimp [A,defect]; field_simp; ring
  have hi : Integrable (fun s : ℝ => s^2-(X+2*b)*s) μ :=
    D.integrable_second.sub (D.integrable_first.const_mul _)
  have H := integral_congr_ae interp
  have hsum : Integrable (fun s : ℝ => X⁻¹+(s^2-(X+2*b)*s)/A) μ := (integrable_const X⁻¹).add (hi.div_const A)
  rw [integral_sub hsum ((defect_integrable D hx b).div_const A),
    integral_add (integrable_const _) (hi.div_const A),integral_div,integral_div,
    integral_sub D.integrable_second (D.integrable_first.const_mul _),integral_const_mul] at H
  have matched := ((unique_reservoir D).2.2.2 b (heavy μ) (light μ)).2 ⟨rfl,rfl,rfl⟩
  have m0 : (∫ _ : ℝ,X⁻¹ ∂μ)=mass μ*X⁻¹ := by simp [mass,smul_eq_mul]
  rw [m0,←matched.1] at H
  change continuum μ X=_ at H
  change continuum μ X=(light μ+heavy μ)*X⁻¹+(second μ-(X+2*b)*first μ)/A-_ at H
  rw [←matched.2.1,←matched.2.2] at H
  have coeff : continuum μ X-neutral μ X= -(∫ s,defect b X s ∂μ)/A := by
    rw [H]; dsimp only [neutral,A]; change _- (light μ/X+heavy μ/(X+b))=_
    field_simp; ring
  change photon μ 0 X*((continuum μ X-neutral μ X)/photon μ 0 X)=_ ∧ _
  constructor
  · rw [mul_div_assoc',mul_div_cancel_left₀ _ free.ne']; exact coeff
  · unfold relative; rw [coeff]
    have pos : 0≤∫ s,defect b X s ∂μ := integral_nonneg_of_ae (D.support_nonneg.mono fun s hs =>
      div_nonneg (mul_nonneg hs (sq_nonneg _)) (add_nonneg hx.le hs))
    exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos) ap.le) free.le

end UV.PhotonReservoir

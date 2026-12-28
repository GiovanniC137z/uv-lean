import UV.ZeroWeightedLaw
import UV.ZeroTwistPositive
import UV.ZeroSpinField

/-! The ordinary relative determinant on the shifted spin fibre
is jointly measurable in the actual Maxwell sample and in the
shared depth. Its positive real part defines the full density. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.RelativeSoft.Chord UV.RelativeSoft.FlatPhoton UV.HeatLinkGround
open UV.FurtherCurvatureShell UV.HeatLinkMaxwell UV.NextCurvatureLaw
open UV.ContinueRelativeSpectralMoment
attribute [local instance] Measure.Subtype.measureSpace

local notation "V" => OSFourSpace
variable (D : ChordFrame) {L : ℝ} (hL : 0 < L) (θ : V) (s e : ℝ)

open UV.WilsonCharge
open scoped ContDiff
variable {m : ℝ}

def spinWeight (m : ℝ) (y : Draw) :=
  let b := rescaled D L s y.1 y.2
  (Twist.determinant (D.dilate hL) b.hs (L • θ) e b.ha.continuous (L*m)).re

theorem spin_block_meas (m : ℝ) (k l : RelativeSpinMode) :
    Measurable (fun y : Draw =>
      let b := rescaled D L s y.1 y.2
      Twist.spin (D.dilate hL) b.hs (L • θ) e b.ha.continuous (L*m) k l) := by
  let F := D.dilate hL
  let B := fun y : Draw => rescaled D L s y.1 y.2
  have hh (j : Fin 4) :
      Measurable (fun y => Twist.block F (B y).hs (L • θ) e (B y).ha.continuous k.2 l.2 k.1 j) := by
    simp_rw [Twist.block_entry]
    have h : Continuous (fun T : Space D hL →L[ℂ] Space D hL =>
        ⟪spinBasis F 4 (k.1,k.2),T (spinBasis F 4 (j,l.2))⟫) := by fun_prop
    exact (h.comp_stronglyMeasurable
      ((shifted_meas D hL θ s e).sub (shifted_meas D hL θ s 0))).measurable
  simp only [Twist.spin,Twist.divided,Matrix.mul_apply]
  exact Finset.measurable_sum _ fun j _ => (hh j).mul_const _

theorem twist_controlled (hm : 0 < m) (l : TorusMode) (hl : D.mom l = θ+θ) :
    Controlled (spinWeight D hL θ s e m) := by
  let F := D.dilate hL
  have ht : F.mom l = L • θ + L • θ := by
    change L • D.mom l = _
    rw [hl,smul_add]
  have hm' := mul_pos hL hm
  obtain ⟨C,hC,hd⟩ := Twist.det_control F (L • θ) hm' l ht
  let b := fun y : Draw => rescaled D L s y.1 y.2
  let X := fun y => Twist.spin F (b y).hs (L • θ) e (b y).ha.continuous (L*m)
  have hp (y : Draw) : LatticePeriodic F.basis (b y).A :=
    rescaled_periodic D L s y.1 y.2 hL
  have H (y) := hd (b y).σ (b y).hs e (b y).ha (hp y)
  constructor
  · have hu : Measurable (fun y => Twist.determinant F (b y).hs (L • θ) e
        (b y).ha.continuous (L*m)) := by
      apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset TorusMode))
        (f:=fun t y => (1+spinCut (X y) t).det)
      · intro t
        simp only [Matrix.det_apply',Matrix.add_apply,spinCut]
        apply Finset.measurable_sum
        intro p _
        exact measurable_const.mul (Finset.measurable_prod _
          (fun j _ => measurable_const.add (spin_block_meas D hL θ s e m _ _)))
      · exact tendsto_pi_nhds.mpr (fun y => (H y).1)
    exact Complex.continuous_re.measurable.comp hu
  · intro y
    exact (Twist.twist_positive F (b y).hs (L • θ) e hm' l ht (b y).ha (hp y)).1
  · refine ⟨C,hC,fun y => ?_⟩
    have he : (b y).σ^4 = y.1.val^2 := by
      change Real.sqrt y.1.val ^ 4 = _
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt y.1.property.1.le]
    exact (Complex.abs_re_le_norm _).trans ((H y).2.trans_eq (by rw [he]))

end UV.RelativeSpectrum
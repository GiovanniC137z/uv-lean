import UV.OpticalEndpointInfiniteScalar

/-! Each mark carries exactly half of the correct denominator. Conjugation at the opposite end keeps the same signed frequency. Suppression of harmonic momentum is explicit. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open ContinuousLoop

def branchEnd (h : ℝ) (s transverse : Bool) (p : M.Path) (t : ℝ) (k : Spatial) (ν : ℝ) : ℂ :=
  if transverse then M.cutTrans h s (p.val t) ‖k‖ ν*UV.openingFourierWave ν t
  else M.cutScalar h s p t k ν

def viewEnd (h : ℝ) (s transverse second : Bool)
    (p : M.Path) (t : ℝ) (k : Spatial) (ν : ℝ) : ℂ :=
  if second then conj (M.branchEnd h s transverse p t k ν)
  else M.branchEnd h s transverse p t k ν

def edgeCap (h : ℝ) : Power :=
  (Power.const (M.transLimit h) (M.trans_limit_nn h)).cover
    (Power.linear (M.scalarLimit h) (M.scalar_limit_pos h).le)

theorem omitted_end (h : ℝ) (s a e : Bool) (p : M.Path) (t ν : ℝ) :
    M.viewEnd h s a e p t 0 ν=0 := by
  cases a <;> cases e <;> simp [viewEnd,branchEnd,cutTrans,cutScalar,instantaneous,unitEnd]

theorem view_square {h : ℝ} (hh : 0<h) (hl : h≤1) (s a e : Bool) {p : M.Path} (hp : M.inside p)
    {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) (k : Spatial) :
    (∫⁻ ν,‖M.viewEnd h s a e p t k ν‖ₑ^2)≤M.widened.pay (M.edgeCap h) p := by
  have b:=M.widened.pay_cover
    (Power.const (M.transLimit h) (M.trans_limit_nn h))
    (Power.linear (M.scalarLimit h) (M.scalar_limit_pos h).le) p
  rw [pay_const,pay_linear] at b
  have v (ν:ℝ) : ‖M.viewEnd h s a e p t k ν‖ₑ=‖M.branchEnd h s a p t k ν‖ₑ := by
    cases e <;> simp only [viewEnd,Bool.false_eq_true,if_false,if_true,←ofReal_norm_eq_enorm,Complex.norm_conj]
  simp_rw [v]
  cases a
  · exact (M.cut_scalar hh hl hp ht s k).trans b.2
  · refine le_trans ?_ b.1
    refine le_trans (le_of_eq ?_) (M.cut_transverse hh hl (M.inside_point hp ht) (norm_nonneg k) s)
    apply lintegral_congr
    intro ν
    simp only [branchEnd,if_true,←ofReal_norm_eq_enorm,norm_mul,UV.opening_fourier_wave_norm,
      mul_one,←ENNReal.ofReal_pow (abs_nonneg _),Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem view_continuous {h : ℝ} (hh : 0<h) (s a e : Bool) (p : M.Path) (k : Spatial) (ν : ℝ) :
    Continuous (fun t=>M.viewEnd h s a e p t k ν) := by
  have d : Continuous (fun t=>M.branchEnd h s a p t k ν) := by
    cases a
    · have c : Continuous (M.aperture p) := M.width_c.comp p.val.continuous
      exact continuous_const.mul (intervalIntegral.continuous_primitive (fun a b =>
        ((Complex.continuous_ofReal.comp (continuous_exp.comp
          (c.neg.mul (continuous_const (y:=‖k‖))))).mul
            (UV.opening_fourier_wave_continuous ν)).intervalIntegrable a b) 0)
    · have c : Continuous (fun t=>M.cutTrans h s (p.val t) ‖k‖ ν) :=
        ((((p.val.continuous.rpow_const (p:=h) (fun _=>Or.inr hh.le)).mul
          (M.pulse_cont.comp p.val.continuous)).mul
          (continuous_exp.comp (((M.width_c.comp p.val.continuous).mul continuous_const).neg))).mul
          continuous_const).div_const _
      exact (Complex.continuous_ofReal.comp c).mul (UV.opening_fourier_wave_continuous _)
  cases e
  · exact d
  · exact continuous_star.comp d

end Model

end UV.OpticalMoment

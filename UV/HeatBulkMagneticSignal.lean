import UV.HeatBulkMagneticRational

/-! The magnetic scalar density is integrable and strictly positive almost everywhere in signed carrier frequency. Its equal-time integral is strictly positive. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)
variable {M:Model} {K:V→V→V→ℝ} (H:M.Spectrum K)
variable (u:Window ℝ) (g:Window S)
namespace Annulus
variable (A:Annulus M)

def density (K:V→V→V→ℝ) (q:ℝ):=timeFactor*signal K A.g q

include H
theorem measurable:Measurable (A.density K):=by
  have z:Measurable (fun p:ℝ×S=>kernel K A.g p.1 p.2):=measurable_const.mul
    (H.measurable.comp (split.symm.measurable.prodMk
      ((A.g.vector_cont.measurable.comp measurable_snd).prodMk
        (A.g.vector_cont.measurable.comp measurable_snd))))
  exact measurable_const.mul z.stronglyMeasurable.integral_prod_right'.measurable

theorem rational_ae:∀ᵐ q:ℝ ∂volume,0<A.density K q ∧
    A.density K q≤timeFactor * (2/(q^2+A.b)):=by
  filter_upwards [regular H,(Set.countable_singleton (0:ℝ)).ae_notMem volume] with q v n
  obtain ⟨l,u⟩:=A.rational_signal q H v (sq_pos_of_ne_zero (show q≠0 from n))
  have p:0<q^2+(A.b+A.ε):=add_pos_of_nonneg_of_pos (sq_nonneg _) (add_pos A.pos A.width)
  exact ⟨mul_pos time_pos ((div_pos (by norm_num) p).trans_le l),
    mul_le_mul_of_nonneg_left u time_pos.le⟩

theorem density_int:Integrable (A.density K):=by
  have b:=A.pos
  refine (integrable_inv_one_add_sq.const_mul (timeFactor*(2*(1+1/A.b)))).mono'
    (A.measurable H).aestronglyMeasurable ?_
  filter_upwards [A.rational_ae H] with q h
  rw [Real.norm_of_nonneg h.1.le,mul_assoc]
  refine h.2.trans (mul_le_mul_of_nonneg_left ?_ time_pos.le)
  field_simp
  nlinarith [sq_nonneg (A.b),sq_nonneg q]

theorem equal_time:0<∫ q,A.density K q:=by
  have e:Function.support (A.density K)=ᵐ[volume] Set.univ:=by
    filter_upwards [A.rational_ae H] with q p
    exact propext (iff_of_true p.1.ne' (mem_univ q))
  rw [integral_pos_iff_support_of_nonneg_ae
    ((A.rational_ae H).mono fun _ p=>p.1.le) (A.density_int H),measure_congr e]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty
end Annulus

end Magnetic
end Volume
end UV.HeatBulk

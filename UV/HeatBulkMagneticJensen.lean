import UV.HeatBulkMagneticSumRules
import UV.HeatBulkMagneticCoefficients

/-! The tangent inequality for the reciprocal, integrated at the recovered mean, gives the Jensen lower bound. Its strict violation is detected by smooth time tests alone. -/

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
open UV.MagneticObstruction
variable {ρ:Measure ℝ}

theorem Candidate.tangent (c:Candidate ρ) [IsProbabilityMeasure ρ] {B x:ℝ}
    (b:0≤B) (p:0<x) (i:Integrable (fun s=>s) ρ) (v:(∫ s,s ∂ρ)=B):
    1/(x+B)≤response ρ x:=by
  let t:=1/(x+B)
  have j:Integrable (fun s=>x+s) ρ:=(integrable_const _).add i
  have l:Integrable (fun _=>2*t) ρ:=integrable_const _
  have a: (∫ s,2*t-t^2*(x+s) ∂ρ) ≤ response ρ x:=by
    refine integral_mono_ae (l.sub (j.const_mul _)) (c.test x p) ?_
    filter_upwards [c.support] with s r
    rw [←one_div,le_div_iff₀ (add_pos_of_pos_of_nonneg p r)]
    nlinarith only [sq_nonneg (1-t*(x+s))]
  rw [integral_sub l (j.const_mul _),integral_const,integral_const_mul,integral_add (integrable_const _) i,
    integral_const,measureReal_univ_eq_one,one_smul,one_smul,v] at a
  refine le_trans (le_of_eq ?_) a
  unfold t
  field_simp
  ring

namespace Annulus
variable (A:Annulus M)
include H in
theorem no_match (c:Candidate ρ) (d:Matches (signal K A.g) (response ρ)):False:=by
  have y:=A.coefficients H c d
  have b:=A.pos.le.trans A.moment_bounds.1
  obtain ⟨h,i,v⟩:=c.sum_rules b y.1 y.2
  have p:=half_pos A.pos
  have e:=A.cap_transfer H c d p (half_lt_self A.pos)
  exact (A.gap p).not_ge ((c.tangent b p i v).trans e)
end Annulus

end Magnetic
end Volume
end UV.HeatBulk

import UV.HeatBulkMagneticDecode
import UV.HeatBulkMagneticConull
import UV.HeatBulkMagneticJensen
import UV.HeatBulkMagneticInterval

/-! Two readings of the obstruction. The first works with the measured random field and extended integrals for all windows away from zero. The second rules out agreement almost everywhere in squared carrier frequency. -/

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

variable {D:Law} (Y:State D Tests)
def Represents (Y:State D Tests) (g:Window S) (ρ:Measure ℝ):Prop:=
  (∀ᵐ s ∂ρ,0≤s) ∧ ∀ u:Window ℝ,Away u→
    (∫⁻ q,probe ρ u q)=ENNReal.ofReal (measured Y u g)
def RepresentsAE (f:ℝ→ℝ) (ρ:Measure ℝ):Prop:=
  (∀ᵐ s ∂ρ,0≤s) ∧ ∀ᵐ x:ℝ ∂volume,0<x→transform ρ x=ENNReal.ofReal (f x)

namespace Annulus
variable (A:Annulus M)
theorem no_weak (h:M.Describes Y K) (l:Represents Y A.g ρ):False:=by
  obtain ⟨u,a,b,_⟩:=isolate (x:=1) zero_lt_one (lt_mem_nhds (zero_lt_one (α:=ℝ)))
  rw [sqrt_one] at b
  have c:=from_window l.1 b ((l.2 u a).trans_lt ENNReal.ofReal_lt_top).ne
  apply A.no_match h.matrix c
  intro v t
  obtain ⟨i,m⟩:=measurement v A.g h
  have r:0≤measured Y v A.g:=integral_nonneg fun _=>sq_nonneg _
  obtain ⟨j,d⟩:=c.decode t r (l.2 v t)
  exact ⟨i,j,m.symm.trans d.symm⟩

theorem no_ae (h:M.Describes Y K) (l:RepresentsAE (frequency K A.g) ρ):False:=by
  obtain ⟨x,p,e⟩:=Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioi.measure_pos volume (Set.nonempty_Ioi (a:=(0:ℝ)))).ne' (ae_restrict_of_ae l.2)
  have c:=from_one l.1 p ((e p).trans_lt ENNReal.ofReal_lt_top).ne
  apply A.no_match h.matrix c
  intro v _
  have i:=(measurement v A.g h).1
  have z:traceAt v (signal K A.g)=ᵐ[volume] traceAt v (fun q=>response ρ (q^2)):=by
    filter_upwards [conull_squares l.2,regular h.matrix,
      (Set.countable_singleton (0:ℝ)).ae_notMem volume] with q t g n
    have j:=sq_pos_of_ne_zero (show q≠0 from n)
    rw [squared q h.matrix,c.finite_read j] at t
    have k:0≤signal K A.g q:=integral_nonneg_of_ae
      (g.mono fun y r=>mul_nonneg spatial_pos.le (r.nonneg _))
    rw [traceAt,traceAt,(ENNReal.ofReal_eq_ofReal_iff (c.nonneg j.le) k).mp t]
  exact ⟨i,i.congr z,integral_congr_ae z⟩
end Annulus

end Magnetic
end Volume
end UV.HeatBulk

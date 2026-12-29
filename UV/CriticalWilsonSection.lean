import UV.CriticalWilsonFieldWindow

/-! Each charged section is the restored determinant of the actual bordé operator. Both spectral limits are proved for its ordinary Taylor coefficients. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (t:DepthPoint)

variable (q:Finset WholeIndex)

def boxSource (X:Sample):=restoredCut (borderSet (Fin l) q) ∘
  jointTable B.D (B.pos t) (B.held t X) v w B.m

theorem box_smooth (X:Sample):ContDiff ℝ ∞ (B.boxSource v w t q X):=
  ((cut_regular _).restrict_scalars ℝ).comp
    (joint_table_smooth B.D (B.pos t) (B.held t X) v w B.m)

theorem box_truncate (n:ℕ) (X:Sample):
    Tendsto (fun S=>response (B.boxSource v w t q (truncate S X)) n) atTop
      (𝓝 (response (B.boxSource v w t q X) n)):=by
  let A:=fun Y=>sectionMatrix B.D (B.pos t) (B.held t Y) q B.m
  let U:=leftTest (spinBasis B.D 4) q v
  let T:=rightTest (spinBasis B.D 4) q (fun i=>(B.m:ℂ)⁻¹ • w i)
  have he (Y):B.boxSource v w t q Y=fun e=>(fromBlocks (A Y e) T (-U) 0).det:=
    funext (cut_determinant B.D (B.pos t) (B.held t Y) (B.per t Y) v w q B.m)
  simp_rw [he]
  apply anchored_response_limit U T (fun S=>A (truncate S X)) (A X)
    (fun S=>section_entry_smooth B.D (B.pos t) (B.held t (truncate S X)) q B.m)
    (section_entry_smooth B.D (B.pos t) (B.held t X) q B.m) n
  intro i j k _
  simp only [A,section_entry_jet]
  have ht:=marked_limit (L:=atTop) (fun S=>B.held t (truncate S X)) (B.held t X)
    (fun S=>B.held_shrink t S X) (B.held_limit t X) B.D.basis (B.pos t) k 0
    (spinBasis B.D 4 i.val) (spinBasis B.D 4 j.val)
  exact tendsto_const_nhds.add (ht.const_mul _)

theorem box_charged (n:ℕ) (X:Sample):
    Tendsto (fun Q=>response (B.boxSource v w t Q X) n) atTop
      (𝓝 (response (B.rawSource v w t X) n)):=
  (open_jet_exhaustion B.D (B.pos t) (B.held t X) (B.smooth t X) (B.per t X)
    B.hm v w n 0).div_const _

end Chords
end UV.CriticalWilson

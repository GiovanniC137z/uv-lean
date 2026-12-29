import UV.MagneticConversionClusterBlock

/-! The entire relative-center integral is a measurable function of the ordinary incidences and times. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial
namespace Block
variable (B:Block) (P:Depth)

variable (F:Field) {α:Type} [MeasurableSpace α] {t:α→B.Site→ℝ} {p:α→B.Slot→S} {x:α→B.Pos}

theorem attenuation_m (d:ℕ):
    Measurable (fun z:S × ℝ=>(P.attenuation d ‖z.1‖ z.2:ℂ)):=by
  unfold Depth.attenuation Depth.w
  fun_prop

theorem vertex_m (b:Measurable p) (i:B.Site):
    Measurable (fun w:α × Sample B.Site=>B.vertex P i (p w.1) w.2):=by
  let g:=fun (j:Fin (B.valence i)) (w:α × Sample B.Site)=>
    (P.attenuation (B.leg i j).d ‖p w.1 ⟨i,j⟩‖ (w.2 i):ℂ)
  have mg (j:Fin (B.valence i)):Measurable (g j):=by
    have a1:Measurable (fun w:α × Sample B.Site=>p w.1 ⟨i,j⟩):=
      ((measurable_pi_iff.mp b) _).comp measurable_fst
    have a2:Measurable (fun w:α × Sample B.Site=>w.2 i):=
      (measurable_pi_apply _).comp measurable_snd
    have u:=(attenuation_m P (B.leg i j).d).comp (a1.prodMk a2)
    exact u
  exact Finset.measurable_fun_prod (f:=g) Finset.univ (fun j _=>mg j)

theorem sample_m (c:Measurable x) (i:B.Site):Measurable (fun z=>anchor (x z) i):=
  (measurable_pi_apply _).comp (anchor_m.comp c)

theorem wave_m (b:Measurable p) (c:Measurable x):
    Measurable (fun z=>B.phaseProduct (p z) (x z)):=by
  let g:=fun (j:B.Slot) (z:α)=>(B.slot j).factor (p z j) (anchor (x z) j.1)
  have w (j:B.Slot):Measurable (g j):=by
    have u:=(B.slot j).factor_m.comp (((measurable_pi_iff.mp b) j).prodMk (B.sample_m c j.1))
    exact u
  exact Finset.measurable_fun_prod (f:=g) Finset.univ (fun j _=>w j)

theorem cov_m (a:Measurable t) (c:Measurable x) (i j:B.Site):
    Measurable (fun z=>F.cov (t z) (anchor (x z)) i j):=
  massive_measurable F (((measurable_pi_iff.mp a) i).sub ((measurable_pi_iff.mp a) j))
    ((B.sample_m c i).sub (B.sample_m c j))

theorem kernel_m (a:Measurable t) (b:Measurable p) (c:Measurable x):
    Measurable (fun z=>B.kernel P F (t z) (p z) (x z)):=by
  have h:=measurable_linked (A:=fun z=>F.cov (t z) (anchor (x z)))
    (f:=fun i z=>B.vertex P i (p z)) (fun _=>F.corr _ _) (B.cov_m F a c) (B.vertex_m P b)
  exact (B.wave_m b c).mul h

theorem amplitude_m (a:Measurable t) (b:Measurable p):
    Measurable (fun z=>B.amplitude P F (t z) (p z)):=
  (B.kernel_m P F (t:=fun z:α × B.Pos=>t z.1) (p:=fun z=>p z.1)
    (a.comp measurable_fst) (b.comp measurable_fst) measurable_snd).stronglyMeasurable.integral_prod_right'.measurable

end Block
end Cluster
end UV.Conversion

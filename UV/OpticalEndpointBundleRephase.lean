import UV.OpticalEndpointBundleExternal

/-! A scalar endpoint insertion uses the same interval Fourier transform as the rephased hop. Multiplication by the spatial phase acts isometrically even on rough L² data. -/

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


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

open UV.SlabPhoton.Vacuum Rotor


variable {n:ℕ} {V:ℝ} {P:M.Ticket n} {f:M.Trial n→M.Space}

def phaseSite (e:Bool) (k:Site) (x:Mesh) :=
  Complex.I*(if e then conj (M.placeWave k x.1) else M.placeWave k x.1)

def endpointWave (e:Bool) (k:Site) :=
  M.phaseAct (M.phaseSite e k)
    (by unfold phaseSite;cases e
        · exact measurable_const.mul ((M.placeWave_c k).measurable.comp measurable_fst)
        · exact measurable_const.mul (Complex.continuous_conj.measurable.comp
            ((M.placeWave_c k).measurable.comp measurable_fst)))
    (fun x=>by cases e <;> simp [phaseSite,M.placeWave_unit])

theorem apply_site {Ω H:Type} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℂ H] {g:Ω→H} (m:StronglyMeasurable g) {k:Ω→Site} (h:Measurable k)
    (T:Site→H→L[ℂ]H) : StronglyMeasurable (fun x=>T (k x) (g x)) := by
  have c:Continuous T:=continuous_of_discreteTopology
  have a:Continuous (fun x:Site × H=>T x.1 x.2):=
    (c.comp continuous_fst).clm_apply continuous_snd
  have e:StronglyMeasurable k:=h.stronglyMeasurable
  exact a.comp_stronglyMeasurable (e.prodMk m)

theorem wave_at_end (q:M.EndVector V P f) (e:Bool) (i:Fin n) :
    StronglyMeasurable (fun u:M.Trial n=>M.endpointWave e (u.2.2 i).1 (f u)) := by
  exact apply_site (k:=fun u=>(u.2.2 i).1) q.m
    (((measurable_pi_apply i).comp measurable_snd.snd).fst) (M.endpointWave e)

theorem scalar_end (v:0<V) (q:M.EndVector V P f) {t:ℝ} (a:t∈Icc 0 M.T) (e:Bool) (i:Fin n) :
    M.EndVector V ((M.endTicket e i).join P)
      (fun u=>M.face e u.1.1 t (u.2.2 i) .gauss • M.endpointWave e (u.2.2 i).1 (f u)) := by
  refine ⟨?_,fun u h=>?_⟩
  · exact (M.face_m measurable_fst.fst measurable_const
      ((measurable_pi_apply i).comp measurable_snd.snd) .gauss e).stronglyMeasurable.smul
        (M.wave_at_end q e i)
  rw [norm_smul,M.face_norm,M.gauss_norm,endpointWave,M.phase_isometry,bill_join,end_bill]
  exact mul_le_mul (M.ray_bounds V u.1.1 h.1 h.2 v a (u.2.2 i)).2.1
    (q.bd u h) (norm_nonneg _) (M.ray_nn ..)

end Model

end UV.OpticalMoment

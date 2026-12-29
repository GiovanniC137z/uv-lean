import UV.OpticalEndpointBundleSection
import UV.OpticalEndpointBundleEnds

/-! The same open-word estimates accept spatial L² states and holonomy jets, with or without electric insertions at the ends. -/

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

theorem fixed_end (v:M.Space) :
    M.EndVector (n:=n) V (.fixed ‖v‖ (norm_nonneg _)) (fun _=>v) :=
  ⟨stronglyMeasurable_const,fun u h=>by rw [bill_fixed]⟩

theorem smooth_end {L:ℝ} {s:ℤ} (v:M.ChargedTest L s) {r:ℕ} (D:Fin r→Fin 3) :
    ∃ C:ℝ,∃ a:0≤C, M.EndVector (n:=n) V (.fixed C a) (fun u=>v.jet D u.2.1) := by
  obtain ⟨C,a,h⟩:=v.jet_bound D
  exact ⟨C,a,(v.jet_cont D).stronglyMeasurable.comp_measurable measurable_snd.fst,
    fun u _=>by rw [bill_fixed];exact h u.2.1⟩

def endTicket (e:Bool) (i:Fin n) : M.Ticket n :=
  ⟨if e then [] else [i],if e then [i] else [],fun _=>1,M.fixed_afford zero_le_one⟩

theorem end_bill (e:Bool) (i:Fin n) (u:M.Trial n) (h:M.ready u) :
    M.chargeBill V (M.endTicket e i) u h=M.ray V u.1.1 h.1 h.2 (u.2.2 i) := by
  cases e <;> simp [chargeBill,endTicket,subtotal]

def rotorEnd (V t:ℝ) (e:Bool) (z:Photon) :=
  if e then conj (M.harmonic V 0 t z) else M.harmonic V 0 t z

theorem rotor_end (v:0<V) (q:M.EndVector V P f) {t:ℝ} (a:t∈Icc 0 M.T) (e:Bool) (i:Fin n) :
    M.EndVector V ((M.endTicket e i).join P)
      (fun u=>M.rotorEnd V t e (u.2.2 i) • f u) := by
  refine ⟨?_,fun u h=>?_⟩
  · have m:Measurable (fun u:M.Trial n=>M.harmonic V 0 t (u.2.2 i)):=
      (M.harmonic_m V).comp (f:=fun u:M.Trial n=>(0,t,u.2.2 i)) (measurable_const.prodMk (measurable_const.prodMk
        ((measurable_pi_apply i).comp measurable_snd.snd)))
    cases e
    · exact m.stronglyMeasurable.smul q.m
    · exact (Complex.continuous_conj.measurable.comp m).stronglyMeasurable.smul q.m
  rw [norm_smul,bill_join,end_bill]
  refine mul_le_mul ?_ (q.bd u h) (norm_nonneg _) (M.ray_nn ..)
  cases e <;> simpa [rotorEnd] using (M.ray_bounds V u.1.1 h.1 h.2 v a (u.2.2 i)).2.2

end Model

end UV.OpticalMoment

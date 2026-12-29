import UV.OpticalEndpointBundleRephase
import UV.OpticalEndpointBundleDeck

/-! Source grammar for charged tests and matrix-valued vertices. Constructors take the physical parameters, endpoints and lists of marks. Integrability is proved by induction. -/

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


variable {n:ℕ} {V:ℝ} {P Q R:M.Ticket n}
inductive ChargedInput (V:ℝ) : M.Ticket n→(M.Trial n→M.Space)→Prop
| fixed (x:M.Space) {C:ℝ} (h:‖x‖≤C) :
    ChargedInput V (.fixed C ((norm_nonneg _).trans h)) (fun _=>x)
| sectionJet {L:ℝ} {s:ℤ} {r:ℕ} (x:M.ChargedTest L s) (D:Fin r→Fin 3)
    {C:ℝ} (h:0≤C) (b:∀ w,‖x.jet D w‖≤C) :
    ChargedInput V (.fixed C h) (fun u=>x.jet D u.2.1)
| scalar {P f} (q:ChargedInput V P f) {t:ℝ} (a:t∈Icc 0 M.T) (e:Bool) (i:Fin n) :
    ChargedInput V ((M.endTicket e i).join P)
      (fun u=>M.face e u.1.1 t (u.2.2 i) .gauss • M.endpointWave e (u.2.2 i).1 (f u))
| rotor {P f} (q:ChargedInput V P f) {t:ℝ} (a:t∈Icc 0 M.T) (e:Bool) (i:Fin n) :
    ChargedInput V ((M.endTicket e i).join P) (fun u=>M.rotorEnd V t e (u.2.2 i) • f u)

theorem input_estimate (v:0<V) {x:M.Trial n→M.Space} (q:M.ChargedInput V P x) :
    M.EndVector V P x := by
  induction q with
  | fixed x h =>exact ⟨stronglyMeasurable_const,fun u _=>by rw [bill_fixed];exact h⟩
  | sectionJet x D h b=>
    exact ⟨(x.jet_cont D).stronglyMeasurable.comp_measurable measurable_snd.fst,
      fun u _=>by rw [bill_fixed];exact b _⟩
  | scalar _ a e i ih=>exact M.scalar_end v ih a e i
  | rotor _ a e i ih=>exact M.rotor_end v ih a e i

inductive HopRule (B:M.LiftData n) (V:ℝ) : M.Ticket n→(M.Trial n→Entry Mesh)→Prop
| bare : HopRule B V (M.bareTicket B) B.bare.entry
| marked (v:0<V) (σ:Fin n→Polarization) (l r:List (Fin n)) :
    HopRule B V (M.contactTicket B l r) (M.contactSeries B V σ l r v).entry
| reverse {P L} (q:HopRule B V P L) : HopRule B V P (fun u=>(L u).dagger)

theorem hop_estimate {B:M.LiftData n} {L:M.Trial n→Entry Mesh} (q:M.HopRule B V P L) :
    M.Priced V P L := by
  induction q with
  | bare=>exact M.priced_bare B V
  | marked v σ l r=>exact M.priced_contact B V σ l r v
  | reverse _ ih=>exact ih.dagger

end Model

end UV.OpticalMoment

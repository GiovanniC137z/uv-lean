import UV.OpticalEndpointBundleClose
import UV.OpticalEndpointBundleEnds

/-! Products of graphs use a common full trajectory, flat holonomy, and photon labels. Only the internal carriers are integrated separately. -/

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
variable {n:ℕ}

variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {V:ℝ} {P Q:M.Ticket n} {F:M.Trial n→X→ℂ} {G:M.Trial n→Y→ℂ}

omit [SFinite μ] in
theorem combine_piece (a:M.Piece V P μ F) (c:M.Piece V Q ν G) :
    M.Piece V (P.join Q) (μ.prod ν) (fun u z=> F u z.1*G u z.2) := by
  refine ⟨(a.m.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (c.m.comp (measurable_fst.prodMk measurable_snd.snd)),fun u h=>?_⟩
  simp_rw [enorm_mul]
  rw [debit_join]
  refine le_trans ?_ (mul_le_mul' (a.abs u h) (c.abs u h))
  exact le_of_eq (lintegral_prod_mul (a.m.comp (measurable_prodMk_left (x:=u))).enorm.aemeasurable
    (c.m.comp (measurable_prodMk_left (x:=u))).enorm.aemeasurable)

omit [SFinite μ] in
theorem scalar_piece (a:M.Piece V P μ F) (c:ℂ) :
    M.Piece V ((Ticket.fixed ‖c‖ (norm_nonneg c)).join P) μ (fun u z=>c*F u z) := by
  refine ⟨measurable_const.mul a.m,fun u h=>?_⟩
  simp_rw [enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top,debit_join,debit,bill_fixed,ofReal_norm_eq_enorm]
  exact mul_le_mul' le_rfl (a.abs u h)

theorem unmarked_piece (n:ℕ) (V:ℝ) :
    M.Piece V (.unit:M.Ticket n) (Measure.dirac ()) (fun _ _=>1) :=
  ⟨measurable_const,fun u h=>by rw [lintegral_dirac,debit_unit,enorm_one]⟩

theorem subtotal_full {l:List (Fin n)} (a:exactList l) (p:M.Path)
    (hp:M.inside p) (h:Gap.envelope p≠⊤) (z:Modes Photon n) :
    M.subtotal V p hp h z l=∏ i,M.ray V p hp h (z i) := by
  rw [subtotal,(List.Perm.map _ a).prod_eq,List.map_ofFn,List.prod_ofFn]
  rfl

end Model

end UV.OpticalMoment

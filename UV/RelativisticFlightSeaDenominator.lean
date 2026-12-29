import UV.RelativisticFlightSeaStrict

/-! The same charged product appears in every numerator and in the strictly positive diagonal trace used for series division. The constant normal reference factor is retained. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
variable (D:PairSpecies d)

open UV.FixedShell

def seaWeight (n:ℕ):M.FlightWeight n where
  pref u:=M.seaVac D u.1
  meas:=(M.sea_meas D).comp measurable_fst
  rate:=M.T*M.seaRate D
  ceiling u h:=by rw [mul_assoc];exact M.sea_bound D _ h.1

variable (p:Preparation)
def polarTerm:Term where
  base:=ℕ × M.History
  μ:=Measure.count.prod M.geometry
  val:=p.folded (M.seaForm D)

def commonTerm:= (M.polarTerm D p).scale (M.decay:ℂ)

theorem polar_good:(M.polarTerm D p).good:=by
  obtain ⟨C,a,b⟩:=M.roof_bound (M.T*M.seaRate D)
  apply p.trace_bound (M.seaForm_m D)
  refine ⟨C,a,fun v w=>⟨M.sea_integrable D v w,?_⟩⟩
  exact (integral_mono_ae (M.sea_integrable D v w).norm (b v w).1
    (M.good_geo.mono fun q h=>M.sea_roof D v w q h)).trans (b v w).2

theorem polar_series:
    HasSum (fun j=>M.seaPair D (p.v j) (p.v j)) (M.polarTerm D p).value:=by
  have i:Integrable (p.folded (M.seaForm D)) (Measure.count.prod M.geometry):=M.polar_good D p
  have a:Integrable (fun j=>M.seaPair D (p.v j) (p.v j)) Measure.count:=i.integral_prod_left
  have s:=(integrable_count_iff.mp a).of_norm.hasSum
  have e:(M.polarTerm D p).value=∑' j,M.seaPair D (p.v j) (p.v j):=by
    change (∫ q,p.folded (M.seaForm D) q ∂Measure.count.prod M.geometry)=_
    rw [integral_prod _ i,integral_countable' i.integral_prod_left]
    simp only [count_real_singleton,one_smul,seaPair,Preparation.folded]
  rwa [e]

theorem denominator:
    (M.commonTerm D p).good ∧ 0<(M.commonTerm D p).value.re ∧ (M.commonTerm D p).value.im=0:=by
  obtain ⟨i,h⟩:=p.nz
  have s:=M.polar_series D p
  have r:=Complex.hasSum_re s
  have z:=Complex.hasSum_im s
  refine ⟨Term.good_scale (M.polar_good D p) _,?_⟩
  rw [commonTerm,Term.value_scale,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  refine ⟨mul_pos M.decay_pos ?_,mul_eq_zero_of_right _ (z.unique ?_)⟩
  · rw [←r.tsum_eq]
    exact r.summable.tsum_pos (fun k=>M.sea_nonneg D (p.v k)) i
      (M.dispersive_diagonal D h).1
  · have e:(fun k=>(M.seaPair D (p.v k) (p.v k)).im)=fun _=>0:=
      funext fun k=>(M.sea_comparison D (p.v k)).2
    rw [e]
    exact hasSum_zero

theorem reference_identity (u:M.Trial n) (v w:State) :
    M.flightInsertion (M.seaWeight D n) (fun _ (_:Unit)=>1) v w (u,())=
      (M.decay:ℂ)*M.seaForm D v w u.1:=by
  simp only [flightInsertion,diagonalWeight,seaWeight,seaForm,seaAmp,entrance,if_true]
  ring

end Model

end UV.OpticalMoment

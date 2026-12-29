import UV.RelativisticFlightSeaCut

/-! The vacuum numerator and its finite products against arbitrary square-integrable polar states. Both sides of the cut have integrable bounds even when individual path amplitudes are complex. -/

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

theorem sea_same:M.half.seaRate D=M.seaRate D:=by rfl

def seaAmp (v:State) (q:M.History) := M.entrance v q*M.seaVac D q
def seaForm (v u:State) (q:M.History) := M.seaAmp D v q*u (M.endAt M.T q)
def seaPair (v u:State) := ∫ q,M.seaForm D v u q ∂M.geometry

theorem seaAmp_m (v:State) : Measurable (M.seaAmp D v) := by
  unfold seaAmp
  exact (M.entrance_m v).mul (M.sea_meas D)
theorem seaForm_m (v u:State) : Measurable (M.seaForm D v u) :=
  (M.seaAmp_m D v).mul ((state_m u).comp (M.end_m _))

theorem sea_roof (v u:State) (q:M.History) (h:M.inside q.1) :
    ‖M.seaForm D v u q‖≤M.roof v u (M.T*M.seaRate D) q := by
  rw [seaForm,seaAmp,mul_right_comm]
  apply M.under_roof
  rw [mul_assoc]
  exact M.sea_bound D q h

theorem sea_integrable (v u:State) : Integrable (M.seaForm D v u) M.geometry := by
  obtain ⟨_,_,b⟩:=M.roof_bound (M.T*M.seaRate D)
  exact (b v u).1.mono' (M.seaForm_m D v u).aestronglyMeasurable
    (M.good_geo.mono fun q h=>M.sea_roof D v u q h)


def finiteAmp (v:State) (s:Finset Site) (q:M.History):=M.entrance v q*M.chargedProduct D q s
def finiteForm (v:State) (s:Finset Site) (q:M.History):=M.finiteAmp D v s q*v (M.endAt M.T q)

variable (v:State) (s:Finset Site)
theorem finiteAmp_m:Measurable (M.finiteAmp D v s):=(M.entrance_m v).mul (M.product_m D s)
theorem finiteForm_m:Measurable (M.finiteForm D v s):=
  (M.finiteAmp_m D v s).mul ((state_m v).comp (M.end_m _))
theorem finiteForm_bd (q:M.History) (h:M.inside q.1):
    ‖M.finiteForm D v s q‖≤M.roof v v (M.T*M.seaRate D) q:=by
  rw [finiteForm,finiteAmp,mul_right_comm]
  apply M.under_roof
  rw [mul_assoc];exact M.product_cap D q h s

theorem cutForm_bd (q:M.History) (h:M.inside q.1):
    ‖M.reflected (M.half.finiteAmp D v s) q‖≤M.roof v v (M.half.T*M.seaRate D) q:=by
  have a:M.reflected (M.half.finiteAmp D v s) q=M.entrance v q*v (M.endAt M.T q)*
      M.reflected (fun z=>M.half.chargedProduct D z s) q:=by
    rw [←M.both_ends]
    simp only [reflected,finiteAmp,map_mul]
    ring
  rw [a]
  apply M.under_roof
  rw [reflected,norm_mul,Complex.norm_conj]
  apply (mul_le_mul (M.half.product_cap D (M.segment false q) (M.cut_inside _ h false) s)
    (M.half.product_cap D (M.segment true q) (M.cut_inside _ h true) s)
    (norm_nonneg _) (exp_nonneg _)).trans
  rw [←Real.exp_add,←mul_add,←mul_add,M.sea_same]
  change exp (M.half.T*(M.seaRate D*(M.half.B (M.cut false q.1)+
    M.half.B (M.cut true q.1))))≤_
  rw [M.B_halves,mul_assoc]

end Model

end UV.OpticalMoment

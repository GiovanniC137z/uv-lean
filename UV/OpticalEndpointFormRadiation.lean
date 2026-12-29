import UV.OpticalEndpointFormPoisson
import UV.OpticalEndpointFormFreeze

/-! Two unit polarizations are constructed in the perpendicular plane at each nonzero reciprocal momentum. The sign of the charged sector does not change the photon frequency. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
namespace Band
variable {cal:Bool} (M:Model cal)

open Submodule
abbrev Waves:=MaxwellMode→ℝ
abbrev Counts:=MaxwellMode→₀ℕ
abbrev PhotonSpace:=ℓ²(MaxwellMode,ℝ)
def frequency (j:MaxwellMode):=‖M.momentum j.2.val‖
def maxwell (k:Counts):=k.sum fun j n=>frequency M j*(n:ℝ)
theorem maxwell_nn (k:Counts):0≤maxwell M k:=by
  unfold maxwell Finsupp.sum frequency
  exact Finset.sum_nonneg fun _ _=>by positivity
theorem maxwell_ground (k:Counts) (h:k≠0):M.d≤maxwell M k:=by
  obtain ⟨j,b⟩:=Finsupp.support_nonempty_iff.mpr h
  have p:(1:ℝ)≤k j:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp b)
  have a:M.d≤frequency M j:=ordered_torus_gap M.hd M.gap j.2.property
  exact (a.trans (le_mul_of_one_le_right (M.hd.le.trans a) p)).trans
    (Finset.single_le_sum (f:=fun i=>frequency M i*(k i:ℝ)) (fun _ _=>by unfold frequency;positivity) b)

abbrev plane (k:NonzeroMode):=(ℝ ∙ M.momentum k.val)ᗮ
theorem plane_size (k:NonzeroMode):Module.finrank ℝ (plane M k)=2:=by
  letI :Fact (Module.finrank ℝ Spatial=2+1):=⟨by simp [Spatial]⟩
  exact Submodule.finrank_orthogonal_span_singleton (norm_pos_iff.mp (M.freq_pos k.property))

def pair (k:NonzeroMode):OrthonormalBasis (Fin 2) ℝ (plane M k):=
  (stdOrthonormalBasis ℝ (plane M k)).reindex (finCongr (plane_size M k))

def polarization (j:MaxwellMode):UnitVector Spatial:=
  ⟨(pair M j.2 j.1).val,(pair M _).orthonormal.norm_eq_one _⟩
theorem perpendicular (j:MaxwellMode):
    inner ℝ (M.momentum j.2.val) (polarization M j).val=0:=
  mem_orthogonal_singleton_iff_inner_right.mp (pair M j.2 j.1).property

def amplitude (r:ℝ) (k:NonzeroMode):=
  √(UV.NeutralTipMaxwell.weight M.δ (radius M r) k.val/(2*M.cellSize))
theorem amplitude_sq (r:ℝ) (k:NonzeroMode):
    amplitude M r k^2=exp (-(2*radius M r*‖M.momentum k.val‖))/‖M.momentum k.val‖/(2*M.cellSize):=by
  have a:=M.cellSize_pos
  rw [amplitude,UV.NeutralTipMaxwell.weight,if_neg k.property,sq_sqrt (by positivity)]
  rfl
theorem amplitude_sum (r:ℝ):Summable (fun k=>amplitude M r k^2):=by
  have a:=UV.NeutralTipMaxwell.weight_sum M.hd M.gap (radius_pos M r)
  apply ((a.1.subtype (fun k=>k≠0)).div_const (2*M.cellSize)).congr
  intro k
  rw [amplitude_sq]
  simp only [Function.comp_apply,UV.NeutralTipMaxwell.weight,if_neg k.property,Model.momentum]

end Band

end UV.WilsonForm

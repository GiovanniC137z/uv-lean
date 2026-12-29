import UV.OpticalEndpointLightHeatData
import UV.ThermalFreeDiagonal

/-! Construct the free form on the product of the radial and unselected photon spectra. The separate sublevel hypotheses are compact resolvent in the respective free eigenbases. No joint compactness is postulated. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
open UV.ThermalPair Transfer
variable {A B:Type} [IsProbabilityMeasure P]

def Positive (b:HilbertBasis (A × B) ℂ (State P)) (E:A × B→ℝ):Prop:=
  ∀ t:ℝ,0<t→∀ x:State P,(∀ᵐ w ∂P,0≤(x w).re)→∀ᵐ w ∂P,0≤(flow b x E t w).re

structure Product (A B:Type) (P:Measure Ω) [IsProbabilityMeasure P] where
  b:HilbertBasis (A × B) ℂ (State P)
  r:A→ℝ
  k:B→ℝ
  ref:A × B
  zero:r ref.1+k ref.2=0
  unit:b ref=vacuum P
  radial:∀ i,0≤r i
  photon:∀ j,0≤k j
  first:∀ C,{i|r i≤C}.Finite
  second:∀ C,{j|k j≤C}.Finite
  heatR:Positive b (fun i=>r i.1)
  heatK:Positive b (fun i=>k i.2)
namespace Product
variable (U:Product A B P)
def E (i:A × B):ℝ:=1+(U.r i.1+U.k i.2)
theorem lowest (i:A × B):1≤U.E i:=le_add_of_nonneg_right (add_nonneg (U.radial _) (U.photon _))
theorem pos (i:A × B):0<U.E i:=zero_lt_one.trans_le (U.lowest _)
theorem finite (C:ℝ):{i|U.E i≤C}.Finite:=by
  refine ((U.first C).prod (U.second C)).subset ?_
  intro i h
  change 1+(U.r i.1+U.k i.2)≤C at h
  exact ⟨show U.r i.1≤C from by linarith only [h,U.photon i.2],
    show U.k i.2≤C from by linarith only [h,U.radial i.1]⟩

def scale (i:A × B):ℂ:=((√(U.E i))⁻¹:ℝ)
theorem scale_le (i:A × B):‖U.scale i‖≤1:=by
  rw [scale,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (U.lowest i))
theorem scale_small (ε:ℝ) (p:0<ε):{i|ε≤‖U.scale i‖}.Finite:=by
  apply (U.finite (ε⁻¹^2)).subset
  intro i h
  have m:=U.pos i
  change ε≤‖U.scale i‖ at h
  rw [scale,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    le_inv_comm₀ p (sqrt_pos_of_pos m)] at h
  exact (sq_sqrt m.le).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) h _)

def J:OccupationHilbert (A × B)→L[ℂ] State P:=
  U.b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (occupationDiagonal U.scale zero_le_one U.scale_le)
theorem comp:IsCompactOperator U.J:=(occupationDiagonal_compact U.scale zero_le_one U.scale_le
  U.scale_small).clm_comp U.b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
theorem bounded (x:OccupationHilbert (A × B)):‖U.J x‖≤‖x‖:=by
  change ‖U.b.repr.symm (occupationDiagonal U.scale zero_le_one U.scale_le x)‖≤_
  rw [LinearIsometryEquiv.norm_map]
  exact ((occupationDiagonal U.scale zero_le_one U.scale_le).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x)
      (occupationDiagonal_norm U.scale zero_le_one U.scale_le))
end Product


end UV.RadialLight

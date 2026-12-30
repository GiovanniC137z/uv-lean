import UV.MovingIndividual
import UV.MovingTests

/-! At fixed h the exact threshold is three halves. The equality case already diverges before forming any mixture. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}

open UV.HeatLinkDeterminant
variable {m κ α C : ℝ} {w : ℝ → ℝ} {B : NormalReciprocalBasis}


theorem threshold (D : Switch d u χ) (hh : 0<h) (hd : 2*h<d)
    (hw : GroundLaw (metric u χ h) q w) (B : NormalReciprocalBasis)
    (hm : 0<m) (hk : 0<κ) (ha : 0<α) :
    (IntegrableOn (tested B m κ α 0 w) (Ioc 0 1) ↔ 2*α<3) ∧
    (2*α<3 → ∀ N : ℝ,0≤N → IntegrableOn (tested B m κ α N w) (Ioc 0 1)) := by
  obtain ⟨hw',hlog⟩ := individual D hh hd hw
  obtain ⟨hup,hdown⟩ := radial_rates B hm hk ha
  obtain ⟨_,hq,_,hn,hint,_⟩ := hw
  have hi : IntegrableOn w (Ioc 0 1) := Integrable.of_integral_ne_zero (hint.trans_ne one_ne_zero)
  have ht (hfin : 2*α<3) (N : ℝ) (hn' : 0≤N) : IntegrableOn (tested B m κ α N w) (Ioc 0 1) := by
    apply rest ha hm hk hn' hn hi
    have hl := (hlog N).add (hup hfin)
    rw [add_zero] at hl
    filter_upwards [hl.eventually_lt_const (by
      rw [neg_mul,neg_mul,neg_div]; exact neg_lt_zero.mpr (by positivity)),
      hw',self_mem_nhdsWithin] with r h1 h2 (hr : 0<r)
    rw [tested,←exp_log h2,rpow_def_of_pos hr (-N),←exp_add,←exp_add,exp_le_one_iff]
    apply nonpos_of_mul_nonpos_right _ (pow_pos hr 3)
    linarith only [h1]
  refine ⟨⟨?_,fun hfin => ht hfin 0 le_rfl⟩,ht⟩
  intro hfin
  by_contra! habove
  refine fails (b:=B) (m:=m) (κ:=κ) (α:=α) (w:=w) ?_ hfin
  filter_upwards [(hdown habove).eventually_ge_atTop (1-(-2*q*h^2/3)),
    (hlog (-1)).eventually_const_le (sub_lt_self _ zero_lt_one),hw',self_mem_nhdsWithin]
    with r h1 h3 h2 (hr : 0<r)
  rw [tested,←exp_log h2,rpow_def_of_pos hr (-1),rpow_def_of_pos hr (-0),←exp_add,←exp_add,exp_le_exp]
  apply le_of_mul_le_mul_left _ (pow_pos hr 3)
  linarith only [h1,h3]

end UV.MovingCollar

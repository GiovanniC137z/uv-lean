import UV.ZeroKuboFiniteProof
import UV.HeatBulkMarginal

/-! The field-strength calculation with the full harmonic readout retained in every displacement and every quadrature. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)


open private frequency_ge_one from UV.HeatLinkMaxwellModes
variable {I:Type} [Fintype I] (k:I→MeanZeroMode) (X:Slots I→ℝ)

def sampling (a R:ℝ) (k:I→MeanZeroMode) (i:Slots I):=screen a R (k i.1)^2

theorem pay (p:MeanZeroMode) (x:V):
    latticeFrequency p*‖loadMode hr a p x‖≤normalize hr*screen a R p*‖x‖:=by
  have hp:=zero_lt_one.trans_le (frequency_ge_one p)
  have hv:=vol_pos hr
  have hn:0<normalize hr:=by unfold Harmonics.normalize;positivity
  have hs:0<screen a R p:=exp_pos _
  rw [loadMode,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity:
    0<normalize hr*screen a R p/latticeFrequency p),←mul_assoc,mul_div_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_left (norm_transverse p x) (by positivity)

theorem slot_metric:
    (∑ i,screen a R (k i)^2*‖input X i‖^2)≤metric (sampling a R k) X:=by
  rw [metric,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type]
  apply le_trans _ (Finset.single_le_sum (f:=fun j:Fin 2=>∑ l,sampling a R k (i,j,l)*X (i,j,l)^2)
    (fun j _=>Finset.sum_nonneg fun _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ 0))
  simp only [sampling,input,EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,Finset.mul_sum,le_refl]

theorem screened_strength:
    vol hr*strength k (feeds hr a k X)≤R^2*metric (sampling a R k) X:=by
  have f:strength k (feeds hr a k X)≤normalize hr^2*(∑ i,screen a R (k i)^2*‖input X i‖^2):=by
    rw [strength,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have b:=pow_le_pow_left₀ (mul_nonneg (zero_lt_one.trans_le (frequency_ge_one (k i))).le
      (norm_nonneg _)) (pay (a:=a) hr (k i) (input X i)) 2
    rw [mul_pow]
    rwa [mul_pow,mul_pow,mul_pow,mul_assoc (normalize hr^2)] at b
  apply (mul_le_mul_of_nonneg_left f (vol_pos hr).le).trans
  rw [←mul_assoc,normalizing]
  exact mul_le_mul_of_nonneg_left (slot_metric k X) (sq_nonneg _)

end Volume
end UV.HeatBulk

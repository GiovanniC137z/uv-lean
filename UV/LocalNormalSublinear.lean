import UV.LocalNormalPressure

/-! The strict exponent threshold is used only for the sublinear depth cost. All finite-order spatial estimates allow the width to approach zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field


def qcost (P:Depth) (t:ℝ):ℝ:=(1+t^2)^(5*P.δ/3)

theorem qcost_m (P:Depth):Measurable (qcost P):=by unfold qcost;fun_prop

theorem qcost_unit (P:Depth) (t:ℝ):1≤qcost P t:=
  one_le_rpow (by nlinarith) (by have h:=P.power;positivity)

theorem inv_width (P:Depth) (t:ℝ) {n:ℕ} (h:n≤5):
    (P.w t)⁻¹^n≤P.L⁻¹^n*qcost P t:=by
  have p:=P.length
  have b:=P.power
  rw [Depth.w,Real.rpow_neg (by positivity),mul_inv,inv_inv,mul_pow,
    ←Real.rpow_natCast ((1+t^2)^(P.δ/3)),←rpow_mul (by positivity)]
  have a:(n:ℝ)≤5:=by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
    (by nlinarith) (by nlinarith)) (by positivity)

theorem sublinear (P:Depth) (d:P.δ<3/5) {ε:ℝ} (p:0<ε):
    ∃ C:ℝ,0≤C ∧ ∀ x,qcost P x≤ε*x^2+C:=by
  let b:=5*P.δ/3
  have l:0≤b:=by unfold b;have :=P.power;positivity
  obtain ⟨R,h⟩:=eventually_atTop.1
    ((tendsto_rpow_neg_atTop (show 0<1-b by unfold b;linarith)).eventually (gt_mem_nhds p))
  refine ⟨ε+(max R 1)^b,by positivity,fun x=>?_⟩
  rcases le_total R (1+x^2) with k|k
  · have t:=mul_le_mul_of_nonneg_right (h _ k).le (by positivity:0≤1+x^2)
    rw [←rpow_add_one (by positivity),show -(1-b)+1=b by ring] at t
    change (1+x^2)^b≤_
    linarith [show 0≤(max R 1)^b by positivity]
  have g:qcost P x≤(max R 1)^b:=
    rpow_le_rpow (by positivity) (k.trans (le_max_left ..)) l
  exact g.trans (by linarith [show 0≤ε*x^2 by positivity])


end UV.LocalNormal

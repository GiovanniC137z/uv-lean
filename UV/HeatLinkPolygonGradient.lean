import UV.HeatLinkPolygonPoincare

/-! A smooth zero-mean real field satisfies both physical Maxwell estimates with the exact squared gradient on the original period cell. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Polygon

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.ExtendCurvaturePotential UV.NextCurvatureLaw UV.CellSpectrum Periodic
open UV.CriticalWilson.Modes
variable {R : ℝ} {D : ChordFrame}
variable (hr : 0 < R)
local notation "μR" => HeatLinkMarks.cellVolume (frame hr)
variable (B : Connection (frame hr))
open UV.CriticalWilson

def test (B : Connection (frame hr)) : Modes.Test (physical hr) :=
  ⟨B.A,B.smooth,B.periodic⟩

def gradientSquare (B : Connection (frame hr)) :=
  ∑ i : Fin 4, grad (physical hr) ((test hr B).component i)

theorem nonneg : 0 ≤ gradientSquare hr B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem components {g : V → V} (c : Continuous g) (p : ∀ x,‖g x‖ ≤ B.M+B.M) :
    (∫ x, ‖g x‖^2 ∂μR) =
      ∑ i : Fin 4, mass (physical hr) (fun x => ((g x i:ℝ):ℂ)) := by
  have h (i : Fin 4) : Integrable (fun x => ‖g x i‖^2) (cellVolume (frame hr)) := by
    refine bounded_int _ (B:=(B.M+B.M)^2) (by fun_prop) (fun x => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ _).trans (p x)) _
  simp only [mass,physical_frame,Complex.norm_real,EuclideanSpace.norm_sq_eq (g _)]
  exact integral_finset_sum _ (fun i _ => h i)

theorem controlled (mean : ∀ i : Fin 4,(∫ x, B.A x i ∂μR) = 0) :
    Controlled B (gradientSquare hr B) := by
  refine ⟨nonneg hr B,?_,fun d => ?_⟩
  · rw [components hr B B.ha (fun x => (B.hb x).trans (le_add_of_nonneg_right B.hm)),
      gradientSquare,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    refine poincare hr ((test hr B).smooth_component i) ?_
    change (∫ x, (B.A x i : ℂ) ∂μR) = 0
    rw [integral_complex_ofReal,mean,Complex.ofReal_zero]
  have hc := B.ha
  rw [components hr B (g:=fun x => Periodic.diff B.A x d) (by unfold Periodic.diff;fun_prop)
    (fun x => (diff_bound B x d).trans_eq (two_mul _)),gradientSquare,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Periodic.diff,PiLp.sub_apply,Complex.ofReal_sub]
  exact translation ((test hr B).smooth_component i) d


end UV.SlabPhoton.Polygon

import UV.SquareFubini

/-! Absolute integration of the signed spin and area statistic, first jointly then over the respective normal coordinates. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



def pairLaw := standard.prod standard
def triple := pairLaw.prod standard
instance pair_probability : IsProbabilityMeasure pairLaw := by unfold pairLaw; infer_instance
instance triple_probability : IsProbabilityMeasure triple := by unfold triple;infer_instance
def U (z : (V × V) × V) := z.1.2
def Vv (z : (V × V) × V) := z.1.1
def W (z : (V × V) × V) := z.2

theorem U_mp : MeasurePreserving U triple standard :=
  (measurePreserving_snd (μ:=standard)).comp (measurePreserving_fst (μ:=pairLaw))
theorem V_mp : MeasurePreserving Vv triple standard :=
  (measurePreserving_fst (ν:=standard)).comp (measurePreserving_fst (μ:=pairLaw))
theorem W_mp : MeasurePreserving W triple standard := measurePreserving_snd

theorem spin_rich (σ : ℝ) : Rich triple (fun z => spin σ (U z) (Vv z) (W z)) := by
  simp_rw [spin_chart,relative,bare,radius]
  have hu := joint U_mp U_mp
  have hv := joint V_mp V_mp
  have hw := joint W_mp W_mp
  have hc := (joint U_mp V_mp).sq
  have hb := ((hu.sq.add hv.sq).sub (((constant triple 6).mul hu).mul hv)).add
    ((constant triple 4).mul hc)
  exact (constant triple _).mul (((hb.add hw.sq).add
    (((constant triple _).mul (hu.add hv)).mul hw)).sub
    ((constant triple _).mul ((joint U_mp W_mp).sq.add (joint V_mp W_mp).sq)))

def statistic (σ : ℝ) (z : (V × V) × V) :=
  spin σ (U z) (Vv z) (W z) * (σ^2/2 * oriented (U z) (Vv z))^2

theorem statistic_int (σ : ℝ) : Integrable (statistic σ) triple := by
  have ha := ((coordinate U_mp 0).mul (coordinate V_mp 1)).sub
    ((coordinate U_mp 1).mul (coordinate V_mp 0))
  exact ((spin_rich σ).mul ((constant triple (σ^2/2)).mul ha).sq).int

theorem gram_int : Integrable (fun z : V × V => F z.2 z.1 * gram z.2 z.1) pairLaw := by
  have hu : MeasurePreserving Prod.snd pairLaw standard := measurePreserving_snd
  have hv : MeasurePreserving Prod.fst pairLaw standard := measurePreserving_fst
  have hR := joint hu hu
  have hS := joint hv hv
  have hc := (joint hu hv).sq
  have hb := ((hR.sq.add hS.sq).sub (((constant pairLaw 6).mul hR).mul hS)).add
    ((constant pairLaw 4).mul hc)
  have hF := ((hb.add ((constant pairLaw 4).mul hR)).add
    ((constant pairLaw 4).mul hS)).add (constant pairLaw 24)
  exact (hF.mul ((hR.mul hS).sub hc)).int

theorem plane_share {σ : ℝ} (hs : 0<σ) :
    (∫ z,statistic σ z ∂triple)/σ^8 =
    (∫ z,F z.2 z.1 * gram z.2 z.1 ∂pairLaw)/96 ∧
    (∫ z,statistic σ z ∂triple)/σ^8 = -3 := by
  have hg : (∫ z,F z.2 z.1 * gram z.2 z.1 ∂pairLaw)= -288 := by
    rw [pairLaw,integral_prod _ gram_int,gram_average]
  have he (u v : V) :
      (∫ w,statistic σ ((v,u),w) ∂standard)=σ^8/16*(F u v * oriented u v^2) := by
    change (∫ w,spin σ u v w * (σ^2/2*oriented u v)^2 ∂standard) = _
    rw [integral_mul_const,(spin_average σ u v).2]
    ring
  have h := statistic_int σ
  unfold triple pairLaw at h
  rw [hg,triple,pairLaw,integral_prod _ h, integral_prod _ h.integral_prod_left]
  simp_rw [he,integral_const_mul]
  rw [area_average]
  constructor <;> field_simp <;> ring

end UV.ClosedSquare

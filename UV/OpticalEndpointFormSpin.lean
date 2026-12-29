import UV.OpticalEndpointArbitraryLifts

/-! A single active slot for the scalar and two orthonormal particle spinors for the derivative hop. Their resolution is exactly the positive mass projector used by the Clifford corner. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.OpticalMoment UV.SectorPlane UV.FixedShell
open UV.OpticalMoment.Model
namespace Band


open UV.OpticalMoment.AllStrength UV.FurtherOptical
abbrev SpinFrame (n:ℕ):=Fin n→Slot→ℂ
def unitFrame {n:ℕ} (u:SpinFrame n):Prop:=
  ∀ i j,(∑ a,u j a*conj (u i a))=if i=j then 1 else 0
def one:SpinFrame 1:=fun _ a=>if a=0 then 1 else 0
def two:SpinFrame 2:=fun i=>if i=0 then ![1/((√2:ℝ):ℂ),0,1/((√2:ℝ):ℂ),0]
  else ![0,1/((√2:ℝ):ℂ),0,1/((√2:ℝ):ℂ)]
theorem one_unit : unitFrame one:=by
  intro i j
  fin_cases i;fin_cases j
  norm_num [one,Fin.sum_univ_succ]
theorem one_resolution (a b:Slot):
    (∑ i,one i a*conj (one i b))=scalarBit a b:=by
  by_cases h:a=0 <;> by_cases k:b=0 <;> simp [one,scalarBit,h,k]

theorem half:
    1/((√2:ℝ):ℂ)*conj (1/((√2:ℝ):ℂ))=1/2:=by
  rw [map_div₀,map_one,Complex.conj_ofReal,div_mul_div_comm,←sq ((√2:ℝ):ℂ),←Complex.ofReal_pow,
    sq_sqrt (by norm_num)]
  norm_num
theorem two_unit : unitFrame two:=by
  intro i j
  have a:=half
  norm_num at a
  fin_cases i <;> fin_cases j <;>
    norm_num [two,Fin.sum_univ_succ,a]
theorem two_resolution (a b:Slot):
    (∑ i,two i a*conj (two i b))=particle a b:=by
  have p:beta=euclideanGamma 0:=by simp [beta,diracSlash,massAxis]
  have h:=half
  norm_num at h
  rw [particle_expr,p]
  fin_cases a <;> fin_cases b <;>
    norm_num [two,Fin.sum_univ_succ,h,euclideanGamma,Matrix.one_apply]

end Band

end UV.WilsonForm

import UV.LocalNormalWindow

/-! The heat lapse is the square of the local depth. Endpoints may share a coordinate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {ι:Type} [Fintype ι] {u v:Sample ι→ℝ}
variable {α:Type}
namespace Window
variable (a:Window u)

include a

theorem sq:Window (fun x=>u x^2):=by
  obtain ⟨B,p,i,j⟩:=a.lip
  obtain ⟨C,k,t,w⟩:=a.inv
  refine ⟨a.meas.pow_const _,fun x=>sq_pos_of_pos (a.pos x),
    ⟨2*B^2,by positivity,fun x=>?_,fun x y=>?_⟩,C^2,k*2,by positivity,fun r z x h=>?_⟩
  · exact (pow_le_pow_left₀ (a.pos _).le (i _) 2).trans (by nlinarith)
  · rw [sq_sub_sq,norm_mul]
    have b:‖u x+u y‖≤B+B:=by
      rw [Real.norm_of_nonneg (add_pos (a.pos x) (a.pos y)).le]
      exact add_le_add (i x) (i y)
    exact (mul_le_mul b (j x y) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [←inv_pow,pow_mul,←mul_pow]
  have y:=a.pos x
  exact le_trans (by nlinarith [show 0≤(u x)⁻¹ by positivity])
    (pow_le_pow_left₀ (by positivity) (w _ z x h) 2)

theorem tame:Tame (fun _:α=>fun x=>(u x:ℂ)):=by
  obtain ⟨B,p,i,j⟩:=a.lip
  refine ⟨fun _=>Complex.measurable_ofReal.comp a.meas,B,0,p,fun _ r _ x _=>?_⟩
  rw [pow_zero,mul_one,Complex.norm_real,Real.norm_of_nonneg (a.pos x).le]
  exact ⟨i x,fun y _=>by rw [←Complex.ofReal_sub,Complex.norm_real];exact j x y⟩

end Window
end UV.LocalNormal

import UV.OpticalEndpointFormCell
import UV.OpticalEndpointArbitraryLifts

/-! Multiplication by the Fourier charge translates the matter label. Normalization uses the spatial volume, with the same phase orientation on particles and holes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.OpticalMoment UV.SectorPlane
open UV.OpticalMoment.Model
namespace Band
variable {cal:Bool} (M:Model cal)

theorem translate (k p:Site) (x:Spatial):
    M.placeWave (k-p) x=M.placeWave k x*conj (M.placeWave p x):=by
  have w:M.momentum (k-p)=M.momentum k-M.momentum p:=by
    ext i
    simp [Model.momentum,orderedTorusMomentum,mul_sub]
  rw [placeWave,placeWave,placeWave,w,inner_sub_left,Complex.ofReal_sub,sub_mul,
    sub_eq_add_neg,Complex.exp_add,←Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]

def basisTone (k:Site) (x:Spatial):ℂ:=M.placeWave k x/(√M.cellSize:ℂ)

theorem wave_translate (k p:Site) (x:Spatial):
    basisTone M (k-p) x=basisTone M k x*conj (M.placeWave p x):=by
  rw [basisTone,basisTone,translate];ring

theorem wave_inner (k l:Site):
    (∫ x,basisTone M l x*conj (basisTone M k x) ∂M.cellLaw)=if k=l then 1 else 0:=by
  have a (x:Spatial):basisTone M l x*conj (basisTone M k x)=M.placeWave (l-k) x/(M.cellSize:ℂ):=by
    rw [basisTone,basisTone,translate,map_div₀,Complex.conj_ofReal,div_mul_div_comm,←sq,
      ←Complex.ofReal_pow,sq_sqrt M.cellSize_pos.le]
  simp_rw [a]
  rw [integral_div]
  by_cases h:k=l
  · have o:M.momentum 0=0:=by ext i;simp [Model.momentum,orderedTorusMomentum]
    have q (x:Spatial):M.placeWave 0 x=1:=by simp [placeWave,o]
    rw [if_pos h,h,sub_self]
    simp_rw [q]
    rw [integral_const,M.cell_volume_eq,Complex.real_smul,mul_one,
      div_self (Complex.ofReal_ne_zero.mpr M.cellSize_pos.ne')]
  rw [if_neg h,wave_zero M (sub_ne_zero.mpr (Ne.symm h)),zero_div]

end Band

end UV.WilsonForm

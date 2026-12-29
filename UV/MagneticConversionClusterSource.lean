import UV.MagneticConversionClusterIncidence

/-! Spatial probes can also have unbounded Fourier support. Bounded measurable vector amplitudes suffice because the curl is linear and a Poisson factor remains. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial

structure BoundedProbe where
  b:VectorPacket
  m:∀ i,Measurable (b i)
  C:Fin 3→ℝ
  nn:∀ i,0≤C i
  bound:∀ i k,‖b i k‖≤C i

open scoped SchwartzMap

def schwartzProbe (b:Fin 3→𝓢(S,ℂ)):BoundedProbe where
  b:=fun i=>b i
  m:=fun i=>(b i).continuous.measurable
  C:=fun i=>SchwartzMap.seminorm ℝ 0 0 (b i)
  nn:=fun _=>apply_nonneg _ _
  bound:=fun i k=>SchwartzMap.norm_le_seminorm ℝ (b i) k

theorem BoundedProbe.mag_le (o:BoundedProbe) (P:Depth) (i:Fin 3) (k:S):
    ‖magnetic P.L o.b i k‖≤‖Complex.I/(P.L:ℂ)‖*(o.C (i+2)+o.C (i+1))*(1+‖k‖):=by
  have u (a d:Fin 3):‖(k a:ℂ)*o.b d k‖≤o.C d*(1+‖k‖):=by
    rw [norm_mul,mul_comm,Complex.norm_real]
    exact mul_le_mul (o.bound d k) ((PiLp.norm_apply_le k a).trans (by linarith))
      (norm_nonneg _) (o.nn d)
  rw [magnetic,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (u _ _) (u _ _))

def Leg.curl (P:Depth) (o:BoundedProbe) (i:Fin 3) (a:Bool):Leg where
  d:=1
  pos:=by decide
  coeff:=magnetic P.L o.b i
  measurable:=by
    have d (j:Fin 3):Measurable (fun k:S=>(k j:ℂ)):=
      Complex.continuous_ofReal.measurable.comp (PiLp.continuous_apply 2 _ j).measurable
    exact measurable_const.mul (((d _).mul (o.m _)).sub ((d _).mul (o.m _)))
  C:=‖Complex.I/(P.L:ℂ)‖*(o.C (i+2)+o.C (i+1))
  nn:=mul_nonneg (norm_nonneg _) (add_nonneg (o.nn _) (o.nn _))
  bound:=o.mag_le P i
  adj:=a


end Cluster
end UV.Conversion

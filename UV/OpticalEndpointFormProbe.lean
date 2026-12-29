import UV.OpticalEndpointFormDetection
import UV.OpticalEndpointFormBareBlock

/-! Application of real radial probes to the photon-vacuum constant-pair occupation. The resulting matrix element is a bounded linear functional of the scalar L² coordinate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}
variable (s:M.E.detPower<2)

def signal (r:ℝ):=(√(d.f r):ℂ)*entryCost M e s r
theorem signature:regularProbe (signal M d e s):=by
  have a:=hop_reg M e s one_unit
  refine ⟨d.m.sqrt.complex_ofReal.mul (a.measurable (ket bright) (ket (vac 1))),?_⟩
  intro K h u
  obtain ⟨A,b⟩:=a.local_bound (ket bright) (ket (vac 1)) K h u
  refine ⟨√d.hi*A,fun r hr=>?_⟩
  rw [signal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul (sqrt_le_sqrt (d.cap (u hr))) (b _ hr) (norm_nonneg _) (sqrt_nonneg _)

theorem nonvanishing (b:M.E.b=0) (unit:M.g=1):
    ∀ r∈interval,signal M d e s r≠0:=fun r hr=>
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (d.pos hr)).ne')
    (entry_ne M e b unit r s)

def testReal {f:ℝ→ℝ} (u:realCore f):C ℂ:=
  tensor (f:=fun r=>(f r:ℂ)) (by
    refine ⟨Complex.ofRealCLM.contDiff.comp u.1,Subset.trans (closure_mono ?_) u.2⟩
    exact fun _ h k=>h (by simp [k])) 1

theorem fibre_entry (r:ℝ) (a b:ℂ):
    offBlock M s e one_unit r (Finsupp.single bright a) (Finsupp.single (vac 1) b)=
    conj a*(b*entryCost M e s r):=by
  have p:= (hop_reg M e s one_unit).pair r
  have u (i:fibres 1) (a:ℂ): Finsupp.single i a=a • ket i:=by
    ext k;by_cases h:k=i
    · subst k;simp [ket]
    simp [ket,Finsupp.single_eq_of_ne h]
  rw [u,u,p.scale,p.right_smul];rfl

theorem detect_hop {f:ℝ→ℝ} (u:realCore f) (x:C ℂ):
    interaction M d e s one_unit (place bright (testReal u)) (place (vac 1) x)=
    ⟪viewer (signature M d e s) u,rad d x⟫:=by
  rw [interaction,Chart.potential,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [radial_ae,(view_mem (signature M d e s) u).coeFn_toLp,d.lift_rep scalar x]
    with r hr a b
  change (d.f r:ℂ)*offBlock M s e one_unit r (Finsupp.single bright ((f r:ℂ)*1))
    (Finsupp.single (vac 1) (x.val r))=_
  rw [mul_one,fibre_entry,Complex.conj_ofReal,viewer,a,rad,b,RCLike.inner_apply,view,
    starRingEnd_self_apply,Chart.field,Complex.real_smul,signal]
  change _= ((√(d.f r):ℂ)*x.val r)*((f r:ℂ)*((√(d.f r):ℂ)*entryCost M e s r))
  have q:(√(d.f r):ℂ)^2=(d.f r:ℂ):=by rw [←Complex.ofReal_pow,sq_sqrt (d.pos hr).le]
  linear_combination -((f r:ℂ)*x.val r*entryCost M e s r)*q

end Lowest

end UV.WilsonForm

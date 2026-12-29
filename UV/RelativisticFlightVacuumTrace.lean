import UV.RelativisticFlightVacuumTransfer

/-! Trace-class preparations are tested through any summable family of nonorthogonal columns. Absolute convergence includes both the preparation index and the full normal Fourier index. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay
variable (M:Model) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

variable (l:ℤ) (p:Preparation)

def vacuum:ℝ:=∑' i,pure M e h l M.T (p.v i)

def entries (a:ℕ × ℤ):ℂ:=matrixElement M e h l M.T (p.v a.1) a.2

theorem trace_summable:Summable (fun i=>pure M e h l M.T (p.v i)):=
  (p.trace.mul_left (exp (M.T*bound M e h))).of_nonneg_of_le
    (fun i=>(pure_bound M e h l M.T (p.v i) M.ht.le).1)
    (fun i=>(pure_bound M e h l M.T (p.v i) M.ht.le).2)

theorem vacuum_positive:0<vacuum M e h l p ∧
    vacuum M e h l p≤exp (M.T*bound M e h)*(∑' i,‖p.v i‖^2):=by
  have b:=trace_summable M e h l p
  obtain ⟨i,w⟩:=p.nz
  constructor
  · exact b.tsum_pos (fun k=>(pure_bound M e h l M.T (p.v k) M.ht.le).1) i
      (pure_pos M e h l M.T (p.v i) M.ht.le w)
  rw [←tsum_mul_left]
  exact b.tsum_le_tsum (fun i=>(pure_bound M e h l M.T (p.v i) M.ht.le).2)
    (p.trace.mul_left _)

theorem sum_positive_entries (z:ℕ × ℤ→ℂ) (w:ℕ × ℤ→ℝ) (g:ℕ→ℝ)
    (r:∀ i,z i=(w i:ℂ)) (b:∀ i,0≤w i)
    (a:∀ i,HasSum (fun j=>w (i,j)) (g i)) (k:Summable g):
    Summable (fun i=>‖z i‖) ∧ HasSum z (Complex.ofReal (∑' i,g i)):=by
  have t:Summable w:=(summable_prod_of_nonneg b).mpr
    ⟨fun i=>(a i).summable,k.congr (fun i=>(a i).tsum_eq.symm)⟩
  have j:∑' i,w i=∑' i,g i:=t.tsum_prod.trans (tsum_congr fun i=>(a i).tsum_eq)
  have d:HasSum w (∑' i,g i):=j ▸ t.hasSum
  refine ⟨t.congr (fun i=>?_), (Complex.ofRealCLM.hasSum d).congr_fun r⟩
  rw [r,Complex.norm_real,Real.norm_of_nonneg (b i)]

theorem trace_absolute:Summable (fun a=>‖entries M e h l p a‖) ∧
    HasSum (entries M e h l p) (vacuum M e h l p:ℂ):=
  sum_positive_entries (entries M e h l p)
    (fun a=>blockValue M e h l M.T (p.v a.1) a.2) (fun i=>pure M e h l M.T (p.v i))
    (fun a=>block_real M e h l M.T (p.v a.1) M.ht.le a.2)
    (fun a=>block_nn M e h l M.T (p.v a.1) M.ht.le a.2)
    (fun i=>(block_total M e h l M.T (p.v i) M.ht.le).hasSum) (trace_summable M e h l p)

end UV.WilsonForm.FlightVacuum

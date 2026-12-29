import UV.RelativisticFlightVacuumEvolution

/-! For any family of block forms with one common lower shift, the unnormalized vacuum transfer is absolutely summable over all angular blocks and preparation columns. Positivity is strict on nonzero data. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] {ι:D→ₗ[ℂ] X}
open FlightVacuum

variable {I:Type} (q:I→D→D→ℂ) (c:∀ i,Closed ι (q i)) (s T:ℝ) (w:ℕ→I→X)

def entry (a:ℕ×I):ℂ:=⟪w a.1 a.2,evolve (c a.2) s T (w a.1 a.2)⟫

def FinitePositive (value:ℕ×I→ℂ) (upper:ℝ):Prop:=
    Summable (fun a=>‖value a‖) ∧
    ∃ z:ℝ,HasSum value (z:ℂ) ∧ 0<z ∧ z≤upper

theorem bound_trace (t:∀ i,Trial ι (q i)) (p:0≤T) {m:ℕ→ℝ}
    (a:∀ k,HasSum (fun i=>‖w k i‖^2) (m k)) (b:Summable m)
    (d:∃ k,0<m k):
    FinitePositive (entry q c s T w) (exp (T*s)*∑' k,m k):=by
  let u:=fun y:ℕ×I=>‖w y.1 y.2‖^2
  let z:=fun y:ℕ×I=>FlightVacuum.diagonal (c y.2) s T (w y.1 y.2)
  have g:Summable u:=(summable_prod_of_nonneg (fun _=>sq_nonneg _)).mpr
    ⟨fun k=>(a k).summable,b.congr (fun k=>(a k).tsum_eq.symm)⟩
  have f:∑' y,u y=∑' k,m k:=g.tsum_prod.trans (tsum_congr fun k=>(a k).tsum_eq)
  have r (y:ℕ×I):entry q c s T w y=(z y:ℂ):=by
    rw [entry,show z y=⟪w y.1 y.2,evolve (c y.2) s T (w y.1 y.2)⟫.re from rfl,
      time_square _ _ p,Complex.ofReal_re]
  have h (y:ℕ×I):0≤z y:=diagonal_nn _ _ p _
  have k (y:ℕ×I):z y≤exp (T*s)*u y:=diagonal_upper _ _ p _
  have y:=(g.mul_left (exp (T*s))).of_nonneg_of_le h k
  refine ⟨y.congr (fun i=>?_ ),∑' i,z i,(Complex.ofRealCLM.hasSum y.hasSum).congr_fun r,?_,?_⟩
  · rw [r,Complex.norm_real,Real.norm_of_nonneg (h i)]
  · obtain ⟨j,jp⟩:=d
    have v:∃ i,w j i≠0:=by
      by_contra! e
      have l:=a j
      simp only [e,norm_zero,zero_pow (by decide:2≠0)] at l
      exact jp.ne (l.unique hasSum_zero).symm
    obtain ⟨i,hv⟩:=v
    exact y.tsum_pos h (j,i) (diagonal_strict (c i) s (t i) p hv)
  rw [←f,←tsum_mul_left]
  exact y.tsum_le_tsum k (g.mul_left _)

end UV.WilsonForm.AngularVacuum

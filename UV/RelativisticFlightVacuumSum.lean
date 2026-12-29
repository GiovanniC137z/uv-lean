import UV.RelativisticFlightVacuumControl

/-! One common lower bound suffices for a sum of positive forms when only finitely many components see each test. Each residual fermion configuration will give one component. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q p:D→D→ℂ}

theorem sum_control {I:Type} {b:I→D→D→ℂ} (u:∀ i,Admissible ι (b i))
    (k:∀ x,∃ s:Finset I,∀ i∉s,∀ y,b i x y=0):
    Admissible ι (fun x y=>∑' i,b i x y):=by
  have sm (x y:D):Summable (fun i=>b i x y):=by
    obtain ⟨s,h⟩:=k x
    exact summable_of_ne_finset_zero (s:=s) fun i hi=>h i hi y
  refine ⟨⟨fun x y=>?_,fun x y z=>?_,fun x y c=>?_⟩,fun x=>?_,fun y=>?_⟩
  · rw [Complex.conj_tsum]
    exact tsum_congr fun i=>(u i).swap x y
  · rw [←(sm x z).tsum_add (sm y z)]
    exact tsum_congr fun i=>(u i).add x y z
  · rw [←tsum_mul_left]
    exact tsum_congr fun i=>(u i).scale x y c
  · rw [Complex.re_tsum (sm x x)]
    exact tsum_nonneg fun i=>(u i).nn x
  choose d l using fun i=>(u i).bound y
  obtain ⟨s,h⟩:=k y
  let a (i:I):=if i∈s then d i else 0
  have cap (x:D) (i:I):(b i x x).re≤6*(b i (x-y) (x-y)).re+a i*‖ι x‖:=by
    by_cases f:i∈s
    · simpa only [a,if_pos f] using l i x
    have z:b i x y=0:=by rw [←(u i).swap,h i f,map_zero]
    rw [(u i).toPairing.expand,z,h i f]
    simp only [a,if_neg f,Complex.zero_re]
    linarith [(u i).nn x]
  refine ⟨∑' i,a i,fun x=>?_⟩
  obtain ⟨t,w⟩:=k x
  obtain ⟨r,v⟩:=k (x-y)
  let F:=s∪t∪r
  have m:∑' i,a i=∑ i∈F,a i:=tsum_eq_sum fun i hi=>
    if_neg (fun f=>hi (show i∈s∪t∪r by simp [f]))
  rw [m,tsum_eq_sum (s:=F) (f:=fun i=>b i x x)
        (fun i hi=>w i (fun f=>hi (by simp [F,f])) x),
      tsum_eq_sum (s:=F) (f:=fun i=>b i (x-y) (x-y))
        (fun i hi=>v i (fun f=>hi (by simp [F,f])) (x-y)),
      Complex.re_sum,Complex.re_sum,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _=>cap x i

end UV.WilsonForm.FlightVacuum

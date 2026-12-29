import UV.OpticalEndpointFormCharged

/-! Arbitrarily high finite photon occupations are allowed on the core. Their equal-time wave functions are in every finite integral power of the Maxwell vacuum law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open ProbabilityTheory UV.RootMagnetic

abbrev noise:=white MaxwellMode
abbrev osc (k:Counts):Lp ℂ 2 noise:=Oscillator.basis MaxwellMode k

def Moments (f:Waves→ℂ):Prop:=∀ n:ℕ,MemLp f n noise

theorem Moments.mul {f g:Waves→ℂ} (u:Moments f) (v:Moments g):
    Moments (fun x=>f x*g x):=by
  intro n
  haveI:ENNReal.HolderTriple (↑(2*n:ℕ)) (↑(2*n:ℕ)) (↑n):=by
    constructor
    rw [Nat.cast_mul,Nat.cast_ofNat,←two_mul,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ←mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  exact (v (2*n)).mul' (u (2*n))

theorem photon_poly (p:Polynomial ℝ) (i:MaxwellMode):
    Moments (fun x=>((p.eval (x i):ℝ):ℂ)):=by
  have a:Moments (fun x=>(x i:ℂ)):=by
    intro n
    exact ((memLp_id_gaussianReal' n (by finiteness)).comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _:MaxwellMode=>gaussianReal 0 1) i)).ofReal
  induction p using Polynomial.induction_on with
  | C c=>simp only [Polynomial.eval_C];exact fun _=>memLp_const _
  | add p q u v=>
    simp only [Polynomial.eval_add,Complex.ofReal_add]
    exact fun n=>(u n).add (v n)
  | monomial n c u=>
    rw [pow_succ,←mul_assoc]
    simp only [Polynomial.eval_mul,Polynomial.eval_X,Complex.ofReal_mul] at *
    exact u.mul a

theorem occ_moments (k:Counts):Moments (osc k):=by
  let f (i:MaxwellMode) (x:Waves):=(((rootHermite (k i)).eval (x i):ℝ):ℂ)/
    (factorialRoot (k i):ℂ)
  have m (s:Finset MaxwellMode):Moments (fun x=>∏ i∈s,f i x):=by
    induction s using Finset.induction_on with
    | empty=>simp only [Finset.prod_empty];exact fun _=>memLp_const _
    | @insert i s h u=>
      have e:Moments (f i):=by
        simp only [f,div_eq_mul_inv]
        exact fun n=>((photon_poly (rootHermite (k i)) i) n).mul_const _
      simp only [Finset.prod_insert h]
      exact e.mul u
  exact fun n=>(m k.support n).ae_eq (Oscillator.number_polynomial k).symm

end UV.WilsonForm.FlightVacuum

import UV.PhotonLimitBoundary
import UV.PhotonLimitSlope
import UV.PhotonLimitPositiveCS

/-! Midpoint convexity of the exact partition function logarithm and the linear growth bound at fixed spatial radius. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable (S:Cell)

open Sew
theorem mid (x y:ℝ) (a:0≤x) (b:0≤y):
    2*log (S.Z ((x+y)/2))≤log (S.Z x)+log (S.Z y):=by
  have h:=S.adjusted_good ![x,y] (by intro i;fin_cases i <;> first | exact a | exact b)
    (fun _=>Face.blank S)
  have m:=h.cauchy (S.unit y (Face.blank S))
  change ‖S.adjusted x y (Face.blank S) (Face.blank S)‖^2≤
    (S.adjusted x x (Face.blank S) (Face.blank S)).re at m
  rw [empty,empty,gain_self,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_re] at m
  have e: S.gain x y≤1:=by nlinarith
  rw [gain,width,exp_le_one_iff] at e
  linarith

theorem linear (L:ℝ) (h:0≤L):capacity L S.R=2*L*vol S.R:=by
  rw [capacity,slab_prod,measureReal_def,←univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
    Real.volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith),vol,measureReal_def]
  ring

theorem growth:∃ C,Growth (fun L=>log (S.Z L)) C:=by
  let b:=2*vol S.R*(∑' k,price S.m S.σ S.g S.R k)
  refine ⟨|b|,?_,S.mid⟩
  intro L h
  have e:S.Z L≤exp (radius S.m S.σ S.g S.R L):=by
    apply (integral_mono (S.W L).int (integrable_const _) (fun x=>
      (le_abs_self _).trans (dominated S.pos S.ha S.hs S.hg S.hr L S.q x))).trans_eq
    simp
  have v:=log_le_log (S.Z_pos _) e
  rw [log_exp,radius,S.linear L h] at v
  apply v.trans
  calc
    _ = b*L:=by unfold b;ring
    _ ≤ |b| *(1+L):=mul_le_mul (le_abs_self _) (by linarith) h (abs_nonneg _)

end Cell
end UV.PhotonLimit

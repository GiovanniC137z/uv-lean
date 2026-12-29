import UV.MagneticConversionRead
import UV.MagneticConversionColumns

/-! The literal annihilation integral in the spectral representation of the local normal field. Both momenta of a pair are integrated, including the relative momentum at fixed total momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η
variable {α:Type} [MeasurableSpace α] {ν:Measure α} [SFinite ν]
local notation "π₀" => mom.prod ν
namespace Channel
variable (D:Channel ν) (B:Chart μ η) (u:Ratio Λ)


def raw (f:S×α→X) (x:S×α):=D.hit x • B.act (u.actual (D.d x) (D.dn x)) (f x)
def readout (f:S×α→X):=∫ x,D.raw B u f x ∂π₀
def term (n:ℕ) (f:S×α→X):=B.act (u.piece n) (∫ x,D.product n f x ∂π₀)

omit [SFinite ν] in
theorem raw_sum (f:S×α→X) (x:S×α):
    HasSum (fun n=>B.act (u.piece n) (D.product n f x)) (D.raw B u f x):=by
  have a:=(B.exp_sum u (D.dn x) (f x)).const_smul (D.hit x)
  simp only [smul_smul] at a
  simpa only [product,map_smul,kernel,raw] using a

theorem raw_mem {f:S×α→X} (h:D.packet f):Integrable (D.raw B u f) π₀:=by
  obtain ⟨m,r,p,q⟩:=h
  have b:=(product_size tail_mem D.mass).1
  have a:AEStronglyMeasurable (D.raw B u f) π₀:=by
    apply aestronglyMeasurable_of_tendsto_ae (f:=fun n x=>∑ j ∈ Finset.range n,
      B.act (u.piece j) (D.product j f x)) (u:=atTop)
    · intro n
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _=>
        (B.act (u.piece j)).continuous.comp_aestronglyMeasurable
          ((D.km j).aestronglyMeasurable.smul m.1)
    exact .of_forall fun x=>(D.raw_sum B u f x).tendsto_sum_nat
  refine (local_est m b a (mul_nonneg D.cp (show 0≤(1+r)^5 by positivity)) (.of_forall ?_)).1
  intro x
  by_cases e:f x=0
  · simp [raw,e]
  rw [raw,norm_smul,norm_mul,Real.norm_of_nonneg (tail_pos _).le]
  refine mul_le_mul ((D.major x).trans ?_) (B.contract _ _) (norm_nonneg _) ?_
  · apply mul_le_mul_of_nonneg_right _ (mul_nonneg (tail_pos _).le (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one (D.dn x))
      (add_le_add le_rfl (q x e)) 5) D.cp
  exact mul_nonneg (mul_nonneg D.cp (by positivity)) (mul_nonneg (tail_pos _).le (norm_nonneg _))


end Channel
end UV.Conversion

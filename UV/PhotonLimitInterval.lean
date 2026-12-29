import UV.PhotonLimitSequence

/-! Sequential compactness of finite positive measures of prescribed strictly positive mass on the closed unit interval. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


abbrev UnitRay:=Set.Icc (0:ℝ) 1

theorem on_ray (μ:ℕ→Measure UnitRay) [∀ n,IsFiniteMeasure (μ n)] (A:ℝ) (p:0<A)
    (m:∀ n,(μ n).real univ=A):
    ∃ r:ℕ→ℕ,StrictMono r ∧ ∃ ν:Measure UnitRay,IsFiniteMeasure ν ∧ ν.real univ=A ∧
      ∀ f:C(UnitRay,ℝ),Tendsto (fun n=>∫ x,f x ∂μ (r n)) atTop (𝓝 (∫ x,f x ∂ν)):=by
  let P (n:ℕ):=(ENNReal.ofReal A)⁻¹ • μ n
  haveI q (n:ℕ):IsProbabilityMeasure (P n):=by
    refine ⟨?_⟩
    have u:=congrArg ENNReal.ofReal (m n)
    rw [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at u
    simp only [P,Measure.smul_apply,smul_eq_mul,u]
    exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top
  obtain ⟨r,s,ν,l,t⟩:=sequential P
  refine ⟨r,s,ENNReal.ofReal A • ν,⟨by simp⟩,by simp [Measure.real_def,p.le],?_⟩
  intro f
  have w:=(t f).const_mul A
  simp only [P,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal p.le,smul_eq_mul,
    ←mul_assoc,mul_inv_cancel₀ p.ne',one_mul] at w ⊢
  exact w

def grid (n i:ℕ):UnitRay:=
  ⟨min 1 (i/(n:ℝ)),le_min zero_le_one (by positivity),min_le_left ..⟩
theorem grid_apply {n i:ℕ} (p:0<n) (b:i≤n):(grid n i:ℝ)=(i:ℝ)/n:=
  min_eq_right ((div_le_one (by positivity : (0:ℝ)<n)).mpr (by exact_mod_cast b))

end Spectral
end UV.PhotonLimit

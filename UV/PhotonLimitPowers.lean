import UV.PhotonLimitMoments
import UV.PhotonLimitMesh

/-! Push the discrete representing measures along the powers inverse to the mesh sizes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral
variable {F:ℝ→ℝ} {a:ℝ} (h:Hankel F) (p:0≤a)

def powers (x:ℝ) (p:0≤x):C(UnitRay,ℝ):=⟨_,(Real.continuous_rpow_const p).comp continuous_subtype_val⟩
def down (n:ℕ):C(UnitRay,UnitRay):=
  ⟨fun x=>⟨(x:ℝ)^(n+1),pow_nonneg x.property.1 _,pow_le_one₀ x.property.1 x.property.2⟩,by fun_prop⟩
def profile (μ:Measure UnitRay) (t:ℝ):=∫ x,(x:ℝ)^t ∂μ

theorem decay (μ:Measure UnitRay) [IsFiniteMeasure μ] {s t:ℝ} (p:0≤s) (q:s≤t):
    profile μ t≤profile μ s:=by
  have w (u:ℝ) (b:0≤u):Integrable (fun x:UnitRay=>(x:ℝ)^u) μ:=
    (powers u b).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact integral_mono (w t (p.trans q)) (w s p) fun x=>Real.rpow_le_rpow_of_exponent_ge_of_imp
    x.property.1 x.property.2 q fun _ r=>by linarith

include h
theorem fit (b:0<F 0) (n:ℕ):∃ μ:Measure UnitRay,IsFiniteMeasure μ ∧ μ.real univ=F 0 ∧
    ∀ r:ℕ,profile μ (r*gap n)=F (r*gap n):=by
  obtain ⟨ν,i,m,q⟩:=lattice h (gap_pos n).le b
  refine ⟨ν.map (down n),inferInstance,?_,fun r=>?_⟩
  · simpa [Measure.real_def,Measure.map_apply (down n).continuous.measurable MeasurableSet.univ] using m
  let s:=powers _ (mul_nonneg (Nat.cast_nonneg r) (gap_pos n).le)
  rw [profile,integral_map (down n).continuous.measurable.aemeasurable (show AEStronglyMeasurable (fun x:UnitRay=>(x:ℝ)^((r:ℝ)*gap n)) _ from s.continuous.aestronglyMeasurable),←q]
  apply integral_congr_ae
  filter_upwards with x
  change ((x:ℝ)^(n+1))^((r:ℝ)*gap n)=(x:ℝ)^r
  rw [←Real.rpow_natCast_mul x.property.1,show ((n+1:ℕ):ℝ)*((r:ℝ)*gap n)=r by
    unfold gap
    field_simp,Real.rpow_natCast]

end Spectral
end UV.PhotonLimit

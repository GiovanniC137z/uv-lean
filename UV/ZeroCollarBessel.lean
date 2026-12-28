import UV.ZeroCollarTrial
import UV.ContinueCollarBumpSpectral

/-! Bound the first spectral moment of a test by its local energy. The argument subtracts the actual finite eigenmode projection and uses nonnegativity of the residual energy. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {x : ℝ} {f : RealRadialL2} {u g : ℝ → ℝ}

structure Trial (x : ℝ) (u g : ℝ → ℝ) (f : RealRadialL2) : Prop where
  integrable : IntervalIntegrable (quad x u g) volume 0 1
  equation : ∀ {E : ℝ} {w : RealRadialL2} (U : Solution x E w),
    IntervalIntegrable (cross x U.u U.g u g) volume 0 1 ∧
    (∫ r in (0:ℝ)..1,cross x U.u U.g u g r)=E*⟪w,f⟫_ℝ

variable (B : Tower x) (hx : 0≤x) (h : Trial x u g f)

open private trialMap from UV.ContinueCollarDirichletSpectrum

include h in
theorem projected_cross {ι : Type} [Fintype ι] (j : ι ↪ B.index) (c : ι → ℝ) :
    IntervalIntegrable (cross x (waves B j c) (slopes B j c) u g) volume 0 1 ∧
    (∫ r in (0:ℝ)..1,cross x (waves B j c) (slopes B j c) u g r)=
      ∑ i,c i*(B.rate (j i)*⟪B.basis (j i),f⟫_ℝ) := by
  let D := fun i => cross x (B.mode (j i)).u (B.mode (j i)).g u g
  have he : cross x (waves B j c) (slopes B j c) u g =
      fun r => ∑ i,c i*D i r := by
    funext r
    simp only [D,cross,waves,slopes,trialMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,
      Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hi (i : ι) : IntervalIntegrable (fun r => c i*D i r) volume 0 1 :=
    (h.equation (B.mode (j i))).1.const_mul _
  rw [he]
  constructor
  · convert IntervalIntegrable.sum (f:=fun i r => c i*D i r) Finset.univ
      (fun i _ => hi i) using 1
    ext r
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_finset_sum (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [intervalIntegral.integral_const_mul,(h.equation (B.mode (j i))).2]

include hx h in
theorem projection_estimate (s : Finset B.index) :
    ∑ i∈s,B.rate i*⟪B.basis i,f⟫_ℝ^2 ≤ ∫ r in (0:ℝ)..1,quad x u g r := by
  classical
  let j : s ↪ B.index := Function.Embedding.subtype _
  let c : s → ℝ := fun i => ⟪B.basis (j i),f⟫_ℝ
  let v := waves B j c
  let w := slopes B j c
  obtain ⟨hi,he⟩ := waves_form B j c
  obtain ⟨hj,hj'⟩ := projected_cross B h j c
  have hh : 0 ≤ ∫ r in (0:ℝ)..1,quad x u g r+quad x v w r-2*cross x v w u g r := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro r _
    unfold quad cross
    nlinarith only [sq_nonneg (g r-w r),mul_nonneg (wall_nn hx r) (sq_nonneg (u r-v r))]
  rw [intervalIntegral.integral_sub (h.integrable.add hi) (hj.const_mul _),
    intervalIntegral.integral_add h.integrable hi,intervalIntegral.integral_const_mul,he,hj'] at hh
  have hc : ∑ i,c i*(B.rate (j i)*⟪B.basis (j i),f⟫_ℝ)=∑ i,c i^2*B.rate (j i) :=
    Finset.sum_congr rfl fun i _ => by unfold c;ring
  rw [hc] at hh
  have hu : ∑ i,c i^2*B.rate (j i) ≤ ∫ r in (0:ℝ)..1,quad x u g r := by linarith
  rw [←Finset.sum_attach]
  exact le_trans (le_of_eq (by
    change ∑ i : s,B.rate (j i)*c i^2 = ∑ i,c i^2*B.rate (j i)
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)) hu

include hx h in
theorem spectral_moment :
    Summable (fun i => B.rate i*⟪B.basis i,f⟫_ℝ^2) ∧
    (∑' i,B.rate i*⟪B.basis i,f⟫_ℝ^2) ≤ ∫ r in (0:ℝ)..1,quad x u g r := by
  have hi := summable_of_sum_le (f:=fun i => B.rate i*⟪B.basis i,f⟫_ℝ^2)
    (fun i => mul_nonneg (B.positive i).le (sq_nonneg _)) (projection_estimate B hx h)
  exact ⟨hi,le_of_tendsto hi.hasSum (.of_forall (projection_estimate B hx h))⟩

end UV.QuarticTrace
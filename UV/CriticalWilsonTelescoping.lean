import UV.ZeroFlatHeatLaw

/-! Uniform one-dimensional estimates for a translated reciprocal line. The angular gain comes from summing the actual lattice on the locked plane. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)

def taper (x:ℝ):=x/(1+|x|)

theorem taper_range (x:ℝ): |taper x|≤1:=by
  rw [taper,abs_div,abs_of_pos (by positivity:0<1+|x|),div_le_one (by positivity)]
  linarith

theorem taper_step (x:ℝ) {a:ℝ} (ha:0<a):
    (1+|x|)⁻¹^2 ≤ (1+a)/a*(taper (x+a)-taper x):=by
  have h:a/((1+|x+a|)*(1+|x|))≤taper (x+a)-taper x:=by
    unfold taper
    field_simp
    rcases le_total x 0 with hx|hx
    · rcases le_total (x+a) 0 with hy|hy
      · rw [abs_of_nonpos hx,abs_of_nonpos hy];linarith
      · rw [abs_of_nonpos hx,abs_of_nonneg hy];nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy]
    rw [abs_of_nonneg hx,abs_of_nonneg (by linarith:0≤x+a)]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity:0≤(1+a)/a))
  have v:1+|x+a| ≤ (1+a)*(1+|x|):=by
    have u:=abs_add_le x a
    rw [abs_of_pos ha] at u
    nlinarith [mul_nonneg ha.le (abs_nonneg x)]
  field_simp
  linarith only [v]

theorem integer_span (s:Finset ℤ):∃ N:ℕ,s⊆(Finset.range (2*N+1)).image
    (fun j:ℕ=>(j:ℤ)-N):=by
  let N:=s.sup Int.natAbs
  refine ⟨N,fun j hj=>Finset.mem_image.mpr ⟨(j+N).toNat,?_,?_⟩⟩
  · have h:j.natAbs≤N:=Finset.le_sup hj
    rw [Finset.mem_range]
    omega
  · have h:j.natAbs≤N:=Finset.le_sup hj
    omega

theorem axial_positive (s:Finset ℤ) {a:ℝ} (ha:0<a) (b:ℝ):
    ∑ j∈s,(1+|a*(j:ℝ)+b|)⁻¹^2 ≤ (1+a)/a*2:=by
  obtain ⟨N,hN⟩:=integer_span s
  let f:=fun j:ℕ=>a*((j:ℝ)-N)+b
  apply (Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _=>sq_nonneg _)).trans
  rw [Finset.sum_image (by intro i _ j _ h;dsimp at h;omega)]
  have h (i:ℕ): (1+|a*(((i:ℤ)-N:ℤ):ℝ)+b|)⁻¹^2 ≤
      (1+a)/a*(taper (f (i+1))-taper (f i)):=by
    have eq:f (i+1)=f i+a:=by simp [f];ring
    rw [eq]
    simpa [f] using taper_step (f i) ha
  apply (Finset.sum_le_sum (s:=Finset.range _) (fun i _=>h i)).trans
  rw [←Finset.mul_sum,Finset.sum_range_sub (fun j=>taper (f j))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [(abs_le.mp (taper_range (f (2*N+1)))).2,(abs_le.mp (taper_range (f 0))).1]

theorem axial (s:Finset ℤ) {a:ℝ} (ha:a≠0) (b:ℝ):
    ∑ j∈s,(1+|a*(j:ℝ)+b|)⁻¹^2 ≤ (1+|a|)/|a| * 2:=by
  rcases lt_or_gt_of_ne ha with h|h
  · rw [abs_of_neg h]
    have v (j:ℤ):|a*(j:ℝ)+b|=|(-a)*(j:ℝ)+ -b|:=by rw [neg_mul,←neg_add,abs_neg]
    simp_rw [v]
    exact axial_positive s (neg_pos.mpr h) _
  rw [abs_of_pos h]
  exact axial_positive s h _


end UV.CriticalWilson

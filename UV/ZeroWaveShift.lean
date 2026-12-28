import UV.ZeroWaveScore

/-! At each nonzero frequency the shift of the interaction gets
one free covariance times one harmonic readout. Sum the complete
translated Fourier family before evaluating at positions. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)

set_option maxHeartbeats 1200000

open UV.ContinueCurvatureGaussian UV.MaxwellTranslation UV.ResumeCurvatureRawIdentity

variable (j k : MeanZeroMode) (u v : UnitVector V)

theorem raw_score (hu : ⟪D.mom k,u.val⟫ = 0) :
    raw D j v (scoreMode D k u) =
      if j=k then (‖D.mom k‖^2)⁻¹ * ⟪v.val,u.val⟫ else 0 := by
  by_cases he : j=k
  · subst j
    rw [if_pos rfl]
    have hp : u.val ∈ (ℝ ∙ D.mom k)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu
    have ht : wilsonTransverseEntry v u (D.mom k) = ⟪v.val,u.val⟫ := by
      rw [wilsonTransverseEntry,Submodule.starProjection_eq_self_iff.mpr hp]
    have hw := compressed_maxwell_gram (fun _ => 1) (D.mom k) v u
    simp only [WilsonPhotonPolarizations.maxwell,wilsonPhotonDensity,ht,norm_one,
      one_pow,one_div] at hw
    calc
      _ = ∑ i, compressedMaxwellWeight (fun _ => 1) (D.mom k) v i *
            compressedMaxwellWeight (fun _ => 1) (D.mom k) u i := by
        unfold raw compressedGaussianPhoton
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [scoreMode,slot,ite_true,and_self]
        have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
        linear_combination
          (compressedMaxwellWeight (fun _ => 1) (D.mom k) v i *
            compressedMaxwellWeight (fun _ => 1) (D.mom k) u i / 2) * h
      _ = _ := by rw [hw]; ring
  · simp [raw,compressedGaussianPhoton,scoreMode,slot,he]

variable {D} {q : ℝ} (F : Standing D q)

def responseStep (q r : ℝ) := exp (-r*q) * (q^2)⁻¹

def waveProfile (i : Fin 4) :=
  (F.c*F.u.val i) • realTorusMode F.k + (F.d*F.v.val i) • realTorusMode F.l

theorem raw_translated (t : ℝ) (X : Sample) (k : MeanZeroMode) (i : Fin 4) :
    raw D k (osAxis i) (translate (scoreWave F) t X) =
      raw D k (osAxis i) X +
        t*(F.c*(if k=F.k then (q^2)⁻¹*F.u.val i else 0) +
           F.d*(if k=F.l then (q^2)⁻¹*F.v.val i else 0)) := by
  have hu (a : V) : ⟪(osAxis i).val,a⟫ = a i := by
    simp [osAxis,PiLp.inner_apply,EuclideanSpace.single_apply,RCLike.inner_apply]
  have h (j : MeanZeroMode) (w : UnitVector V) (hv : ⟪D.mom j,w.val⟫ = 0)
      (hj : ‖D.mom j‖ = q) :
      (if k=j then (q^2)⁻¹*w.val i else 0) = raw D k (osAxis i) (scoreMode D j w) := by
    rw [raw_score D k j w (osAxis i) hv,hj,hu]
  rw [h _ _ F.transverse F.left,h _ _ F.orthogonal F.right]
  simp only [translate,scoreWave,raw,compressedGaussianPhoton,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end UV.RelativeSoft.FlatPhoton
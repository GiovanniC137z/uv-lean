import UV.LocalNormalSpectrumCompact

/-! A finite family of probes in one isonormal process. Real linear combinations use the same white coordinates before taking the Gaussian law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}
open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder ProbabilityTheory
variable {I J : Type}

variable {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P] (b : HilbertBasis I ℝ P)

theorem white_sq (v : P) : ‖fieldVar b v‖^2 = ‖v‖^2 :=
  (isonormal_sq _ _ (coord_sq b v).summable).trans (coord_sq b v).tsum_eq

def noise : P →ₗᵢ[ℝ] Lp ℝ 2 (white I) where
  toFun := fieldVar b
  map_add' v w := by simpa only [one_smul] using field_linear b v w 1
  map_smul' c v := by simpa only [add_zero,field_zero] using field_linear b v 0 c
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (white_sq b v)

theorem cylinder_ae (v : J → P) (s : Finset J) (c : J → ℝ) :
    ⇑(fieldVar b (∑ i ∈ s, c i • v i)) =ᵐ[white I]
      fun x => ∑ i ∈ s, c i * fieldVar b (v i) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,field_zero]
    exact Lp.coeFn_zero _ _ _
  | @insert j s h ih =>
    let W := ∑ i ∈ s, c i • v i
    filter_upwards [ih,Lp.coeFn_smul (c j) (fieldVar b (v j)),
      Lp.coeFn_add (c j • fieldVar b (v j)) (fieldVar b W)] with x he hf hg
    rw [Finset.sum_insert h,field_linear,hg,Pi.add_apply,hf,Pi.smul_apply,
      smul_eq_mul,Finset.sum_insert h]
    exact congrArg (_ + ·) he

theorem cylinder_char [Countable I] [Fintype J] (v : J → P) (c : J → ℝ) :
    (∫ x, character (pairing c (fun j => fieldVar b (v j) x)) ∂white I) =
      Complex.exp ((-‖∑ i, c i • v i‖^2/2:ℝ):ℂ) := by
  have a := field_character b (∑ i, c i • v i) 1
  simp only [one_pow,one_mul] at a
  rw [←a]
  exact integral_congr_ae ((cylinder_ae b v Finset.univ c).symm.mono
    fun _ eq => congrArg character eq)

end UV.LocalNormal.Spectrum

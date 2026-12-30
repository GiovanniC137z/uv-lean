import UV.LocalNormalSpectrumLift

/-! Linear isometric time slices and continuity in the space-time parameters. No pointwise representative of an L² function is used outside an almost-everywhere identity. -/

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

def sectionMap (m : 0 < M) (t : ℝ) : Space →ₗᵢ[ℝ] Ambient where
  toFun := placed m t
  map_add' v w := by
    apply Lp.ext
    filter_upwards [placed_ae m t (v+w),placed_ae m t v,placed_ae m t w,
      Lp.coeFn_add (placed m t v) (placed m t w),
      (Measure.quasiMeasurePreserving_fst (ν:=(volume:Measure ℝ))).ae (Lp.coeFn_add v w)]
        with z a c d e f
    change (v+w) z.1 = v z.1+w z.1 at f
    rw [a,e,Pi.add_apply,c,d,place,place,place,f,smul_add]
  map_smul' c w := by
    apply Lp.ext
    filter_upwards [placed_ae m t (c • w),placed_ae m t w,Lp.coeFn_smul c (placed m t w),
      (Measure.quasiMeasurePreserving_fst (ν:=(volume:Measure ℝ))).ae (Lp.coeFn_smul c w)]
        with z a d e f
    change (c • w) z.1 = c • w z.1 at f
    rw [RingHom.id_apply,a,e,Pi.smul_apply,d,place,place,f,smul_comm]
  norm_map' := placed_norm m t

theorem section_state (H : Packet h) (m : 0 < M) (t : ℝ) (x : S) :
    sectionMap m t (state H m x) = point H m t x := by
  apply Lp.ext
  filter_upwards [placed_ae m t (state H m x),(feature_mem H m t x).coeFn_toLp,
    (Measure.quasiMeasurePreserving_fst (ν:=(volume:Measure ℝ))).ae (mode_mem H m x).coeFn_toLp]
      with z a c d
  change state H m x z.1 = mode M h x z.1 at d
  change placed m t (state H m x) z = _
  rw [a,point,c,place,d]
  rfl

def atPoint (H : Packet h) (m : 0 < M) (z : ℝ × S) := point H m z.1 z.2

theorem point_cont (H : Packet h) (m : 0 < M) : Continuous (atPoint H m) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have f : Continuous (fun x => ‖atPoint H m x-atPoint H m c‖ ^ 2) := by
    have u (z : ℝ × S) : ‖atPoint H m z‖^2 = massive M h 0 0 := by
      rw [←real_inner_self_eq_norm_sq,atPoint,point_real,sub_self,sub_self]
    have r (x : ℝ × S) : ‖atPoint H m x-atPoint H m c‖^2 =
        massive M h 0 0 - 2*massive M h (x.1-c.1) (x.2-c.2)+massive M h 0 0 := by
      rw [norm_sub_sq (𝕜:=ℝ),u,u,atPoint,atPoint,point_real]; rfl
    simp_rw [r]
    exact (continuous_const.sub (continuous_const.mul
      ((mass_cont H m).comp (show Continuous (fun x : ℝ × S => (x.1-c.1,x.2-c.2)) by fun_prop)))).add
      continuous_const
  have a : Continuous (fun x => ‖atPoint H m x-atPoint H m c‖) := by simpa using f.sqrt
  simpa using a.tendsto c

end UV.LocalNormal.Spectrum

import UV.ContinueOrderedHopSoftPlacements
import UV.ContinueOrderedHopFourierInsertions

/-! The hard branches require no divided soft factor. A scalar mark adds
one whole interval pulse. A transverse mark adds one ordinary complete
straight-link mode. All other appearances of path vertices are expressed as
phase translations of the individual preceding signed increments. -/

noncomputable section
open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath

private theorem time_wave_add (ν u v : ℝ) :
    openingFourierWave ν (u+v) = openingFourierWave ν u * openingFourierWave ν v := by
  unfold openingFourierWave; rw [←Complex.exp_add]; push_cast; congr 1; ring

private theorem space_wave_add (p z w : Spatial) :
    twoBandDisplacementWave p (z+w) = twoBandDisplacementWave p z * twoBandDisplacementWave p w := by
  simp only [twoBandDisplacementWave,inner_add_left,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem temporal_vertex_phases (P : OrderedTwoBandPath) (j : ℕ) (ν : ℝ) :
    openingFourierWave ν (P.time j) = openingFourierWave ν (P.time 0) *
      ∏ i ∈ range j, openingFourierWave ν (P.duration i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ,←mul_assoc,←ih,←time_wave_add,duration,add_sub_cancel]

theorem spatial_vertex_phases (P : OrderedTwoBandPath) (j : ℕ) (p : Spatial) :
    twoBandDisplacementWave p (P.position j) = twoBandDisplacementWave p (P.position 0) *
      ∏ i ∈ range j, twoBandDisplacementWave p (P.step i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ,←mul_assoc,←ih,←space_wave_add,step,add_sub_cancel]

private theorem spatial_row (p x : Spatial) : spatialWave p x = twoBandDisplacementWave p x := by
  rw [spatialWave,twoBandDisplacementWave,real_inner_comm]; congr 1; ring

theorem scalar_interval_mark (P : OrderedTwoBandPath) (j : ℕ) (ν : ℝ) :
    P.pulse j ν = openingFourierWave ν (P.time j) * hoppingPulse ν (P.duration j) := by
  have he (x : ℝ) : Complex.exp (Complex.I*(ν:ℂ)*(x:ℂ)) = openingFourierWave ν x := by
    unfold openingFourierWave; congr 1; ring
  simp only [pulse,he,hoppingPulse,←intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := P.duration j)
    (openingFourierWave ν) (P.time j)
  simp only [zero_add,duration,sub_add_cancel] at h
  rw [←h]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [time_wave_add,mul_comm]

theorem hard_scalar_placement (P : OrderedTwoBandPath) (j : ℕ) (ν : ℝ) (p : Spatial) :
    spatialWave p (P.position j) * P.pulse j ν =
      (openingFourierWave ν (P.time 0)*twoBandDisplacementWave p (P.position 0)) *
      (∏ i ∈ range j, openingFourierWave ν (P.duration i)*twoBandDisplacementWave p (P.step i)) *
      hoppingPulse ν (P.duration j) := by
  rw [spatial_row,P.scalar_interval_mark,P.temporal_vertex_phases j,P.spatial_vertex_phases j,prod_mul_distrib]
  ring

private theorem horizontal_phase (P : OrderedTwoBandPath) (j : ℕ) (ν : ℝ) (p : Spatial) (s : ℝ) :
    thinPlaneWave (thinSpatialPoint ν p)
      (thinSpatialPoint (P.time (j+1)) (P.position j)+s • thinSpatialPoint 0 (P.step j)) =
      (openingFourierWave ν (P.time (j+1))*twoBandDisplacementWave p (P.position j)) *
        twoBandDisplacementWave p (s • P.step j) := by
  simp only [thinPlaneWave,inner_add_right,real_inner_smul_right,carrier_inner,mul_zero,zero_add,
    openingFourierWave,twoBandDisplacementWave,real_inner_smul_left,←Complex.exp_add]
  rw [real_inner_comm p (P.position j),real_inner_comm p (P.step j)]
  push_cast
  congr 1
  ring

theorem transverse_link_mark (P : OrderedTwoBandPath) (j : ℕ) (ν : ℝ) (p : Spatial) (e : UnitVector Spatial) :
    (⟪e.val,P.step j⟫:ℂ)*P.hopWave j ν p =
      (-Complex.I)*(openingFourierWave ν (P.time (j+1))*twoBandDisplacementWave p (P.position j))*
        twoBandLineMode e p (P.step j) := by
  rw [hopWave,wilsonEdgeWave,twoBandLineMode,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le zero_le_one]
  simp_rw [P.horizontal_phase j ν p]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,real_inner_comm e.val (P.step j)]
  ring_nf
  simp [Complex.I_sq]

theorem hard_transverse_placement (P : OrderedTwoBandPath) (j : ℕ) (ν : ℝ) (p : Spatial) (e : UnitVector Spatial) :
    (⟪e.val,P.step j⟫:ℂ)*P.hopWave j ν p =
      (-Complex.I)*(openingFourierWave ν (P.time 0)*twoBandDisplacementWave p (P.position 0)) *
      (∏ i ∈ range (j+1), openingFourierWave ν (P.duration i)) *
      (∏ i ∈ range j, twoBandDisplacementWave p (P.step i)) * twoBandLineMode e p (P.step j) := by
  rw [P.transverse_link_mark,P.temporal_vertex_phases (j+1),P.spatial_vertex_phases j]
  ring

end UV.SectorPlane.OrderedTwoBandPath

import UV.ContinueOrderedHopSoftRoute

/-! The preceding interpolation is instantiated on the actual based phases
on each closed vertical and horizontal current. -/

noncomputable section

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath

def segmentWeight {j : ℕ} (s : ℝ) (i : Fin (j+1)) : ℝ := if i = Fin.last j then s else 1

def basePhase (P : OrderedTwoBandPath) (ν : ℝ) (p : Spatial) : ℝ :=
  ν*P.time 0 + ⟪P.position 0,p⟫

private theorem routed_argument (P : OrderedTwoBandPath) (j : ℕ) (s ν : ℝ) (p : Spatial) :
    (P.basePhase ν p + ∑ i : Fin (j+1), (1*ν*P.duration i+segmentWeight s i*⟪P.step i,p⟫)) =
      ν*P.time (j+1)+⟪P.position j+s • P.step j,p⟫ := by
  simp only [one_mul,sum_add_distrib,←mul_sum]
  have ht : (∑ i : Fin (j+1), P.duration i) = P.time (j+1)-P.time 0 := by
    rw [Fin.sum_univ_eq_sum_range]; exact sum_range_sub _ _
  have hx : (∑ i : Fin j, ⟪P.step i,p⟫) = ⟪P.position j,p⟫-⟪P.position 0,p⟫ := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ⟪P.step i,p⟫)]
    simp only [step,inner_sub_left]; exact sum_range_sub (fun i => ⟪P.position i,p⟫) j
  rw [ht,Fin.sum_univ_castSucc]
  simp only [segmentWeight,Fin.castSucc_ne_last,if_false,one_mul,if_true,Fin.val_last,
    Fin.coe_castSucc,hx,inner_add_left,real_inner_smul_left,basePhase]
  ring

/-- The integrand in the spatial straight link after removing its common
base phase. A vertical mark uses the same expression with ν=s=0. -/
def routedDifference (P : OrderedTwoBandPath) (j : ℕ) (s η μ ν : ℝ) (p : Spatial)
    (v : UnitVector Spatial) : ℂ :=
  (∑ i : Fin (j+1), (((η:ℂ))*(Complex.I*(P.duration i:ℂ)) +
    ((μ*segmentWeight s i:ℝ):ℂ)*twoBandLineMode v 0 (P.step i))) *
    openingFourierWave 1 (P.basePhase ν p) *
    (∫ θ in (0:ℝ)..1, ∏ i : Fin (j+1),
      openingFourierWave (θ*ν) (P.duration i) *
      twoBandDisplacementWave ((θ*segmentWeight s i) • p) (P.step i))

private theorem difference_at (P : OrderedTwoBandPath) (j : ℕ) (s R η μ ν : ℝ) (p : Spatial)
    (v : UnitVector Spatial) (hν : ν = R*η) (hp : p = (R*μ) • v.val) :
    openingFourierWave 1 (ν*P.time (j+1)+⟪P.position j+s • P.step j,p⟫) -
      openingFourierWave 1 (P.basePhase ν p) = (R:ℂ) * P.routedDifference j s η μ ν p v := by
  rw [←P.routed_argument j s ν p]
  simpa only [routedDifference,mul_one, mul_assoc] using
    orderedHop_soft_routed_phase (P.basePhase ν p) R η μ ν p v hν hp (fun _ : Fin (j+1) => 1)
      (segmentWeight s) (fun i => P.duration i) (fun i => P.step i)

/-- The scalar end extracts its spatial radius exactly. The time pulse at
the full incident frequency, including zero, stays on the original interval. -/
theorem density_soft_routing (P : OrderedTwoBandPath) (ν : ℝ) (p : Spatial) :
    P.density ν p = (‖p‖:ℂ) * ∑ j ∈ range P.hops,
      P.routedDifference j 0 0 1 0 p (orderedHopSoftDirection p)*P.pulse j ν := by
  rw [P.density_anchor ν p (P.position 0),mul_sum]
  apply sum_congr rfl
  intro j _
  have h := P.difference_at j 0 ‖p‖ 0 1 0 p (orderedHopSoftDirection p) (by simp)
    (by simpa only [mul_one] using (orderedHop_soft_direction p).symm)
  have hh (x : Spatial) : openingFourierWave 1 (⟪x,p⟫) = spatialWave p x := by
    rw [real_inner_comm]; simp [spatialWave,openingFourierWave,mul_comm]
  simp only [zero_smul,add_zero,zero_mul,zero_add,basePhase,hh] at h
  rw [h,mul_assoc]

private theorem horizontal_at (P : OrderedTwoBandPath) (j : ℕ) (ν : ℝ) (p : Spatial) (s : ℝ) :
    thinPlaneWave (thinSpatialPoint ν p)
      (thinSpatialPoint (P.time (j+1)) (P.position j)+s • thinSpatialPoint 0 (P.step j)) =
      openingFourierWave 1 (ν*P.time (j+1)+⟪P.position j+s • P.step j,p⟫) := by
  simp only [thinPlaneWave,inner_add_right,real_inner_smul_right,carrier_inner,mul_zero,zero_add,
    openingFourierWave,Complex.ofReal_one,one_mul,inner_add_left,real_inner_smul_left]
  rw [real_inner_comm p (P.position j),real_inner_comm p (P.step j)]
  push_cast
  congr 1
  ring

/-- Every projected transverse end contributes its Euclidean four-momentum
radius before any absolute values. The given transverse polarization stays
unit and the internal interpolation retains the actual endpoint direction. -/
theorem transverse_soft_routing (P : OrderedTwoBandPath) (ν : ℝ) (p : Spatial) (e : UnitVector Spatial) :
    let Q := Real.sqrt (ν^2+‖p‖^2)
    P.spatialCurrent ν p e.val = (Q:ℂ) * ∑ j ∈ range P.hops, (⟪e.val,P.step j⟫:ℂ)*
      (∫ s in (0:ℝ)..1, P.routedDifference j s (ν/Q) (‖p‖/Q) ν p (orderedHopSoftDirection p)) := by
  intro Q
  obtain ⟨hν,hp,_,_⟩ := orderedHop_transverse_soft_coordinates ν p
  let w := openingFourierWave 1 (P.basePhase ν p)
  have hclose : (∑ j ∈ range P.hops, ⟪e.val,P.step j⟫) = 0 := by
    simp only [step,inner_sub_right]
    rw [sum_range_sub (fun j => ⟪e.val,P.position j⟫),P.space_closed,sub_self]
  have hcancel : (∑ j ∈ range P.hops, (⟪e.val,P.step j⟫:ℂ)*w) = 0 := by
    rw [←sum_mul,←Complex.ofReal_sum,hclose,Complex.ofReal_zero,zero_mul]
  have he : P.spatialCurrent ν p e.val = ∑ j ∈ range P.hops, (⟪e.val,P.step j⟫:ℂ)*(P.hopWave j ν p-w) := by
    simp only [spatialCurrent,mul_sub,sum_sub_distrib,hcancel,sub_zero]
  rw [he,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm]
  congr 1
  rw [hopWave,wilsonEdgeWave,←intervalIntegral.integral_const_mul]
  have hcont : Continuous (fun s : ℝ => thinPlaneWave (thinSpatialPoint ν p)
      (thinSpatialPoint (P.time (j+1)) (P.position j)+s • thinSpatialPoint 0 (P.step j))) := by
    unfold thinPlaneWave; fun_prop
  have hconst : (∫ _s in (0:ℝ)..1, w) = w := by simp
  rw [←hconst,←intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [P.horizontal_at j ν p s]
  exact P.difference_at j s Q (ν/Q) (‖p‖/Q) ν p (orderedHopSoftDirection p) hν hp

end UV.SectorPlane.OrderedTwoBandPath

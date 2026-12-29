import UV.OpticalEndpointBundleInsertion

/-! A spatial derivative pays its heat length even for contact terms. The harmonic projection uses the same unit spatial directions as the nonzero transverse modes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open UV.SlabPhoton.Vacuum
open Gap Magnetic
variable (V:ℝ) (p:M.Path) (hp:M.inside p) (h:Gap.envelope p≠⊤)

theorem electric_bound (v:0<V) (t:ℝ) (x y:Spatial) (k:LiftIndex) (z:Photon) (d:Polarization) :
    ‖M.electric V p (t,x,y) k z d‖≤M.electricC*M.ray V p hp h z*M.relativeLength p t x y k := by
  have b:=M.ray_bounds V p hp h v (M.clip_in t) z
  have c:=M.ray_nn V p hp h z
  have a:=M.absorb_displacement p t x y k
  have u:=(M.comparison (show p.val (M.clip t)∈Ioc (0:ℝ) 1 from
    ⟨p.property _ (M.clip_in _),hp _ (M.clip_in _)⟩)).2.2
  have r:=M.pulse_pos (p.property _ (M.clip_in t))
  have e:0≤M.relativeLength p t x y k:=zero_le_one.trans (M.relative_one ..)
  have hC:2*√M.κ≤M.electricC:=le_add_of_nonneg_left (by norm_num)
  have q:=a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC e) r.le)
  have s (w:Spatial) (hw:‖w‖≤1) :
      |inner ℝ w (M.cord x y k)|≤M.electricC*M.relativeLength p t x y k*M.pulse (p.val (M.clip t)):=
    (abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hw).trans q)
  rcases d with (_|i)|i
  · exact M.source_scalar V p hp h v t x y k z
  · simp only [electric,sourceWave,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos r,face_norm,space_norm]
    have l:=M.trans_nn (p.val (M.clip t)) z
    refine (mul_le_of_le_one_right (by positivity) (M.flatMean_le ..)).trans ?_
    refine (mul_le_mul (div_le_div_of_nonneg_right b.1 r.le)
      (s _ (M.projected_small z.1 i)) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  simp only [electric,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have j:=(s _ (axis i).property.le).trans (mul_le_of_le_one_right
    (mul_nonneg M.electric_nonneg e) u)
  rw [show M.harmonic V 0 t z=M.harmonic V 0 (M.clip t) z by
    simp only [harmonic,M.clip_self (M.clip_in _)]]
  refine (mul_le_mul b.2.2 j (abs_nonneg _) c).trans_eq ?_
  ring

end Model

end UV.OpticalMoment

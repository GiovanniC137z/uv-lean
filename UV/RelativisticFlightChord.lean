import UV.RelativisticFlightTemporal

/-! A component of the transverse straight chord at the raised optical height. The test e is a physical unit vector orthogonal to p. The optical and carrier-time factors are in W. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

abbrev Visit:=ℝ × ℝ
def chord (y:ℝ):ℂ:=∫ u:ℝ in Ioc 0 1,cis (u*y)
theorem chord_m:Measurable chord:=
  (StronglyMeasurable.integral_prod_right' (ν:=slab 1)
    (f:=fun v:ℝ × ℝ=>cis (v.2*v.1))
    (cis_ct.measurable.comp (measurable_snd.mul measurable_fst)).stronglyMeasurable).measurable
theorem chord_norm (y:ℝ):‖chord y‖≤1:=by
  rw [chord,←intervalIntegral.integral_of_le zero_le_one]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun u=>cis (u*y)) (C:=1) (fun _ _=>(cis_norm _).le)

def ray (p e z:S):ℂ:=
  (exp (-‖p‖*‖z‖):ℂ)*(⟪z,e⟫:ℝ)*chord ⟪z,p⟫

theorem ray_m {W:Type} [MeasurableSpace W] {p e z:W→S} (a:Measurable p) (b:Measurable e)
    (c:Measurable z):Measurable (fun w=>ray (p w) (e w) (z w)):=
  ((Complex.continuous_ofReal.measurable.comp (a.norm.neg.mul c.norm).exp).mul
    (Complex.continuous_ofReal.measurable.comp (dot_m c b))).mul
    (chord_m.comp (dot_m c a))

theorem ray_norm {e:S} (h:‖e‖≤1) (p z:S):‖ray p e z‖≤‖z‖*exp (-‖p‖*‖z‖):=by
  rw [ray,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_of_le_one_right (by positivity) (chord_norm _)).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm z e).trans
    (mul_le_of_le_one_right (norm_nonneg _) h)) (exp_pos _).le

theorem ray_flip {p e:S} (h:⟪p,e⟫=0) (z:S):ray p e (flip p z)= -ray p e z:=by
  simp [ray,flip_parallel,flip_orthogonal h,(flip p).norm_map]

def horizontal (p e:S) (W:Visit→ℂ) (j:Slot) (w:Track):ℂ:=
  W (time j w,height j w)*cis ⟪before w (time j w),p⟫ * ray p e (jump j w)
def current (p e:S) (W:Visit→ℂ) (w:Track):=packet (horizontal p e W) w

theorem horizontal_m {W:Visit→ℂ} (a:Measurable W) (p e:S) (i:Slot):
    Measurable (horizontal p e W i):=
  ((a.comp ((time_m i).prodMk (height_m i))).mul
    (cis_ct.measurable.comp (dot_m (before_m measurable_id (time_m i)) measurable_const))).mul
    (ray_m measurable_const measurable_const (jump_m i))

theorem horizontal_odd {p e:S} (h:⟪p,e⟫=0) (W:Visit→ℂ):
    OddAt (change p) (horizontal p e W):=by
  intro i j w
  unfold horizontal before
  rw [time_change,height_change,travel_parallel,jump_change]
  split
  · rw [ray_flip h,mul_neg]
  rfl

theorem horizontal_sym {p e:S} (h:⟪p,e⟫=0) (m T:ℝ) {W:Visit→ℂ} (a:Measurable W):
    Symmetric (bins m T) (horizontal p e W) (reflect p):=
  ⟨reflect_mp m T p,reflect_zero p,horizontal_m a p e,horizontal_odd h W⟩


end UV.Flight

import UV.NextElasticMark

/-! Radial integration of both orderings in the boosted transfer coordinates. -/
noncomputable section
namespace UV.Elastic
open Real Set MeasureTheory

def backward (g t y : ℝ) := transverse g t y * (radius t y / (radius t y-y))

def symmetric (g t y : ℝ) := longitudinal g t y-(gain g t y+backward g t y)/2

theorem symmetric_point {g t : ℝ} (ht : 0<t) (hg : 0<g) (y : ℝ) :
    symmetric g t y = (1-t)/(2*t*g^2) := by
  have h := radius_gt ht y
  have p : 0<radius t y+y := by linarith [neg_le_abs y]
  have m : 0<radius t y-y := by linarith [le_abs_self y]
  have hr := (abs_nonneg _).trans_lt h
  have a : radius t y/(radius t y+y) = radius t y*(radius t y-y)/(2*t) := by
    field_simp
    nlinarith [radius_sq ht y]
  have d : radius t y/(radius t y-y) = radius t y*(radius t y+y)/(2*t) := by
    field_simp
    nlinarith [radius_sq ht y]
  rw [symmetric,gain,backward,a,d,longitudinal,transverse]
  field_simp
  ring

def rawSym (z t : ℝ) :=
  ∫ y in (cosh z*t-sinh z*width t)..(cosh z*t+sinh z*width t), symmetric (cosh z) t y

def profile (t : ℝ) := width t*(1-t)/t

theorem sym_exact {t : ℝ} (ht : 0<t) (z : ℝ) :
    cosh z*rawSym z t = tanh z*profile t := by
  have h := cosh_pos z
  unfold rawSym
  simp_rw [fun y => symmetric_point ht h y]
  rw [intervalIntegral.integral_const,smul_eq_mul,tanh_eq_sinh_div_cosh,profile]
  field_simp
  ring

theorem profile_integrable {L m : ℝ} (hl : 0<L) (hm : 0<m) :
    IntegrableOn (fun t => weight L m t * profile t) (Ioi 0) := by
  refine integrable_profile hl hm (by unfold profile width; fun_prop) (radial_bound ?_)
  intro t ht
  rw [profile,abs_div,abs_mul,abs_of_pos (ht.trans (width_gt ht)),abs_of_pos ht,mul_comm]
  linarith

def difference (L m z : ℝ) (A : ℝ→ℝ→ℝ) :=
  m/(8*π^2*tanh z) * ∫ t in Ioi (0:ℝ),weight L m t * A z t

theorem boost_weight {L m z : ℝ} {A : ℝ→ℝ→ℝ} {f : ℝ→ℝ}
    (ha : ∀ t : ℝ, 0<t → cosh z*A z t = f t)
    (hi : IntegrableOn (fun t => weight L m t*f t) (Ioi 0)) :
    IntegrableOn (fun t => weight L m t*A z t) (Ioi 0) ∧
    cosh z * difference L m z A = m/(8*π^2*tanh z)*(∫ t in Ioi (0:ℝ), weight L m t*f t) := by
  have hp := cosh_pos z
  have he : (fun t => weight L m t*A z t) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => (weight L m t*f t)/cosh z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [←ha t ht]
    field_simp
  refine ⟨(hi.div_const _).congr he.symm,?_⟩
  rw [difference,integral_congr_ae he,integral_div]
  field_simp

theorem integrated_symmetric {L m z : ℝ} (hl : 0<L) (hm : 0<m) (hz : 0<z) :
    IntegrableOn (fun t => weight L m t * rawSym z t) (Ioi 0) ∧
    cosh z * difference L m z rawSym =
      m/(8*π^2)*(∫ t in Ioi (0:ℝ), weight L m t*profile t) := by
  have eq : (fun t => weight L m t*(tanh z*profile t)) =
      (fun t => tanh z*(weight L m t*profile t)) := by funext t;ring
  have i : IntegrableOn (fun t => weight L m t*(tanh z*profile t)) (Ioi 0) := by
    rw [eq]
    exact (profile_integrable hl hm).const_mul _
  obtain ⟨h,e⟩ := boost_weight (A:=rawSym) (z:=z) (fun t ht => sym_exact ht z) i
  refine ⟨h,?_⟩
  have hp : 0<tanh z := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr hz) (cosh_pos z)
  rw [e,eq,integral_const_mul]
  field_simp

theorem integrated_recoil {L m : ℝ} (hl : 0<L) (hm : 0<m) (z : ℝ) :
    IntegrableOn (fun t => weight L m t * rawRecoil z t) (Ioi 0) ∧
    cosh z * difference L m z rawRecoil =
      m/(8*π^2*tanh z)*(2*z*(∫ t in Ioi (0:ℝ), weight L m t) -
        tanh z*(∫ t in Ioi (0:ℝ), weight L m t*correction t)) := by
  have eq : (fun t => weight L m t*(2*z-tanh z*correction t)) =
      (fun t => 2*z*weight L m t - tanh z*(weight L m t*correction t)) := by funext t;ring
  have a := (weight_integrable hl hm).const_mul (2*z)
  have b' := (correction_integrable hl hm).const_mul (tanh z)
  have i : IntegrableOn (fun t => weight L m t*(2*z-tanh z*correction t)) (Ioi 0) := by
    rw [eq]
    exact a.sub b'
  obtain ⟨h,e⟩ := boost_weight (A:=rawRecoil) (z:=z) (fun t ht => recoil_exact ht z) i
  refine ⟨h,?_⟩
  rw [e,eq,integral_sub a b',integral_const_mul,integral_const_mul]

theorem recoil_bounded (L m z : ℝ) :
    |tanh z*(∫ t in Ioi (0:ℝ), weight L m t*correction t)| ≤
      |∫ t in Ioi (0:ℝ), weight L m t*correction t| := by
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (cosh_pos z),div_le_one (cosh_pos z)]
  apply (sq_le_sq₀ (abs_nonneg _) (cosh_pos z).le).mp
  rw [sq_abs]
  linarith [cosh_sq_sub_sinh_sq z]

end UV.Elastic

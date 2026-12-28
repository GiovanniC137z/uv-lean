import UV.MagneticRateHeat

/-! Normalized ordered insertions of a bounded operator W between the
normal heat evolutions. The last insertion occurs at time t u. Integrating
with density (n+1)uⁿ absorbs the volume of the ordered simplex. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


abbrev unitTime : Measure ℝ := volume.restrict (Ioo 0 1)

def density (n : ℕ) (u : ℝ) : ℝ := (n+1:ℝ)*u^n

def insert (W : NOp) (n : ℕ) (A : ℝ → NOp) (t u : ℝ) : NOp :=
  density n u • (normalModeHeat (t-t*u) * W * A (t*u))

def ordered (W : NOp) : ℕ → ℝ → NOp
  | 0 => normalModeHeat
  | n+1 => fun t => ∫ u,insert W n (ordered W n) t u ∂unitTime

variable {n : ℕ} {W : NOp} {K t u : ℝ} {A : ℝ → NOp}

theorem density_pos (n : ℕ) (hu : 0<u) : 0<density n u := by
  unfold density
  positivity

theorem density_int (n : ℕ) : Integrable (density n) unitTime :=
  ((show Continuous (density n) by unfold density;fun_prop).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

theorem density_one (n : ℕ) : ∫ u,density n u ∂unitTime=1 := by
  rw [unitTime,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ←intervalIntegral.integral_of_le zero_le_one]
  unfold density
  rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,
    zero_pow (Nat.succ_ne_zero _),sub_zero]
  field_simp

theorem early (ht : 0<t) (hu : u ∈ Ioo (0:ℝ) 1) : 0<t-t*u :=
  sub_pos.mpr (mul_lt_of_lt_one_right ht hu.2)

theorem insert_control (hW : ‖W‖≤K) (ht : 0<t) (hu : u ∈ Ioo (0:ℝ) 1)
    (hA : ∀ s,0<s → ‖A s‖≤K^n) :
    ‖insert W n A t u‖ ≤ density n u*K^(n+1) := by
  rw [insert,norm_smul,Real.norm_of_nonneg (density_pos n hu.1).le,pow_succ']
  apply mul_le_mul_of_nonneg_left _ (density_pos n hu.1).le
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans ((mul_le_mul (normalModeHeat_contracts _) hW (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _))) (hA _ (mul_pos ht hu.1)) (norm_nonneg _)
      ((norm_nonneg _).trans hW))

theorem insert_meas (hc : ContinuousOn A (Ioi 0)) (ht : 0<t) (W : NOp) (n : ℕ) :
    AEStronglyMeasurable (insert W n A t) unitTime := by
  letI : SecondCountableTopologyEither ℝ NOp := ⟨Or.inl inferInstance⟩
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
  exact (show ContinuousOn (density n) (Ioo 0 1) by unfold density;fun_prop).smul
    (((heat_op_cont.comp (by fun_prop : ContinuousOn (fun u => t-t*u) (Ioo 0 1))
      (fun _ hu => early ht hu)).mul continuousOn_const).mul
      (hc.comp (by fun_prop : ContinuousOn (fun u => t*u) (Ioo 0 1)) (fun _ hu =>
        mul_pos ht hu.1)))

theorem ordered_bounds (hW : ‖W‖≤K) (n : ℕ) :
    ContinuousOn (ordered W n) (Ioi 0) ∧ ∀ t,0<t → ‖ordered W n t‖≤K^n := by
  induction n with
  | zero => exact ⟨heat_op_cont,fun t _ => by simpa [ordered] using normalModeHeat_contracts t⟩
  | succ n ih =>
    have h (t : ℝ) (ht : 0<t) : ∀ᵐ u ∂unitTime,
        ‖insert W n (ordered W n) t u‖ ≤ density n u*K^(n+1) := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))]
        with u hu
      exact insert_control hW ht hu ih.2
    have hi := (density_int n).mul_const (K^(n+1))
    rw [ordered]
    constructor
    · apply continuousOn_of_dominated (fun _ ht => insert_meas ih.1 ht W n) h hi
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))]
        with u hu
      exact continuousOn_const.smul
        (((heat_op_cont.comp (by fun_prop : ContinuousOn (fun t => t-t*u) (Ioi 0))
          (fun _ ht => early ht hu)).mul continuousOn_const).mul
          (ih.1.comp (by fun_prop : ContinuousOn (fun t => t*u) (Ioi 0)) (fun _ ht =>
            mul_pos ht hu.1)))
    intro t ht
    apply (norm_integral_le_of_norm_le hi (h t ht)).trans_eq
    rw [integral_mul_const,density_one,one_mul]

theorem insert_int (W : NOp) (n : ℕ) (ht : 0<t) :
    Integrable (insert W n (ordered W n) t) unitTime := by
  have h := ordered_bounds (W:=W) le_rfl n
  apply ((density_int n).mul_const (‖W‖^(n+1))).mono' (insert_meas h.1 ht W n)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))]
    with u hu
  exact insert_control le_rfl ht hu h.2

end UV.HorizontalField

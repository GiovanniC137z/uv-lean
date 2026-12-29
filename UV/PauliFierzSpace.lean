import UV.PauliFierzLight

/-! All photon sectors are present. The empty configuration has unit mass and the n-photon sector is weighted by the reciprocal factorial. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

def push (p:Mode × Config):=p.1::p.2
theorem push_m : Measurable push := cons_m measurable_fst measurable_snd

def sheet : ℕ→Measure Config
  | 0=>Measure.dirac []
  | n+1=>(photon.prod (sheet n)).map push

instance sheet_sf (n:ℕ) : SFinite (sheet n) := by
  induction n with
  | zero=>rw [sheet];infer_instance
  | succ n ih=>rw [sheet];infer_instance

theorem on_sheet (n:ℕ) : ∀ᵐ x ∂sheet n,x.length=n := by
  induction n with
  | zero=>rw [sheet];exact (ae_dirac_iff (p:=fun x:Config=>x.length=0) (length_m (measurableSet_singleton 0))).mpr rfl
  | succ n ih=>
    rw [sheet]
    apply (ae_map_iff push_m.aemeasurable (p:=fun x:Config=>x.length=n+1)
      (length_m (measurableSet_singleton (n+1)))).mpr
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=photon)).ae ih] with p h
    exact congrArg Nat.succ h

def wt (n:ℕ) := ((n.factorial:ℝ≥0∞))⁻¹
theorem wt_ne (n:ℕ) : wt n ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
theorem wt_succ (n:ℕ) : wt (n+1)*↑(n+1)=wt n := by
  rw [wt,wt,Nat.factorial_succ,Nat.cast_mul,ENNReal.mul_inv
    (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))) (Or.inl (by finiteness)),
    mul_right_comm,ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      (by finiteness),one_mul]

abbrev fock : Measure Config := Measure.sum fun n=>wt n • sheet n
abbrev Ambient := Lp ℂ 2 fock
theorem fock_integral {F:Config→ℂ} (h:Integrable F fock) :
    (∫ x,F x ∂fock)=∑' n,(wt n).toReal • ∫ x,F x ∂sheet n := by
  rw [integral_sum_measure h]
  simp only [integral_smul_measure]

theorem fock_lintegral (F:Config→ℝ≥0∞) :
    (∫⁻ x,F x ∂fock)=∑' n,wt n*∫⁻ x,F x ∂sheet n := by
  rw [fock,lintegral_sum_measure]
  simp only [lintegral_smul_measure,smul_eq_mul]

end UV.PauliFierz

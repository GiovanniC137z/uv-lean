import UV.WilsonChargeDressedWeight
import Mathlib.Analysis.Analytic.Uniqueness

/-! Connected charged visits of the restored infinite-dimensional determinant.
The auxiliary variable counts full dressed insertions; it is independent of
electric charge. Its value one restores the physical determinant ratio. -/

noncomputable section
namespace UV.WilsonCharge
open UV.SectorPlane UV.WilsonSoft Filter Finset MeasureTheory
open scoped ComplexInnerProductSpace Topology ComplexConjugate

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis I ℂ H) (T : H →L[ℂ] H)

private theorem operator_cycle_diagonal (n : ℕ) :
    hsPowerTrace b T n=∑' i, ⟪b i,(T^(n+2)) (b i)⟫ := by
  rw [show T^(n+2)=T*(T^n*T) by rw [←pow_succ,pow_succ' T (n+1)]]
  simp only [hsPowerTrace,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.mul_apply]

theorem operator_cycle_scale (z : ℂ) (n : ℕ) :
    hsPowerTrace b (z • T) n=z^(n+2)*hsPowerTrace b T n := by
  rw [operator_cycle_diagonal,operator_cycle_diagonal,smul_pow,←tsum_mul_left]
  simp only [ContinuousLinearMap.smul_apply,inner_smul_right]

/-- The positive-photon-order insertion is multiplied by one variable per
charged visit. Its linear displaced and crossed traces share that variable. -/
def connectedVisitWeight [DecidableEq I] (c z : ℂ) :=
  let U := (-z) • T
  Complex.exp (z*c)*schurNuclearDet (fun i => U.adjoint (b i)) (correctionColumn b U)

def connectedVisitCoefficient (c : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => c
  | n+2 => -(-1:ℂ)^(n+2)*hsPowerTrace b T n/((n:ℂ)+2)

variable [DecidableEq I]

private theorem small_visit_series (hT : Summable (fun i => ‖T (b i)‖^2)) (c z : ℂ)
    (small : ‖(-z) • T‖<1) :
    let terms := fun n : ℕ => z^n*connectedVisitCoefficient b T c n
    Summable terms ∧ connectedVisitWeight b T c z=Complex.exp (∑' n,terms n) := by
  intro terms
  let U := (-z) • T
  have sq : Summable (fun i => ‖U (b i)‖^2) := by
    simpa [U,norm_smul,mul_pow] using hT.mul_left (‖z‖^2)
  let tail := fun n : ℕ => hsPowerTrace b U n/((n:ℂ)+2)
  have st : Summable tail := ((hilbert_schmidt_regularized_sections b U small sq).1).of_norm
  have shift (n : ℕ) : terms (n+2)= -tail n := by
    dsimp only [terms,tail,connectedVisitCoefficient,U]
    rw [operator_cycle_scale,show -z=(-1:ℂ)*z by ring,mul_pow]
    ring
  have all := (summable_nat_add_iff 2).mp (show Summable (fun n => terms (n+2)) by
    simpa only [shift] using st.neg)
  refine ⟨all,?_⟩
  rw [connectedVisitWeight,corrected_fredholm_log b U small sq,←Complex.exp_add]
  apply congrArg Complex.exp
  rw [←all.sum_add_tsum_nat_add 2]
  simp_rw [shift]
  rw [tsum_neg]
  simp [terms,connectedVisitCoefficient,Finset.sum_range_succ,tail]

/-- The logarithm on its branch at the free source has the exact cyclic
weight (-1)^(r-1)/r for every loop of r≥2 visits. The displaced one-visit
trace has coefficient c. The expansion is local for arbitrary operator norm. -/
theorem connected_visit_series (hT : Summable (fun i => ‖T (b i)‖^2)) (c : ℂ) :
    HasFPowerSeriesAt (fun z => Complex.log (connectedVisitWeight b T c z))
      (FormalMultilinearSeries.ofScalars ℂ (connectedVisitCoefficient b T c)) 0 := by
  let L := fun z : ℂ => ∑' n, z^n*connectedVisitCoefficient b T c n
  have small : ∀ᶠ z : ℂ in 𝓝 0, ‖(-z) • T‖<1 := by
    have cont : Continuous (fun z : ℂ => ‖(-z) • T‖) := by fun_prop
    exact cont.continuousAt.eventually_lt continuousAt_const (by simp)
  have series : HasFPowerSeriesAt L (FormalMultilinearSeries.ofScalars ℂ (connectedVisitCoefficient b T c)) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [small] with z hz
    simpa only [zero_add,smul_eq_mul,FormalMultilinearSeries.coeff_ofScalars,L] using
      (small_visit_series b T hT c z hz).1.hasSum
  have l0 : L 0=0 := by
    calc
      L 0 = ∑' _ : ℕ, (0:ℂ) := tsum_congr fun n => by cases n <;> simp [connectedVisitCoefficient]
      _ = 0 := tsum_zero
  have im : Tendsto (fun z => (L z).im) (𝓝 0) (𝓝 0) := by
    simpa [l0] using Complex.continuous_im.continuousAt.tendsto.comp series.continuousAt
  apply series.congr
  filter_upwards [small,im.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with z hz hpi
  rw [(small_visit_series b T hT c z hz).2,Complex.log_exp hpi.1 hpi.2.le]

theorem connected_visit_derivative (hT : Summable (fun i => ‖T (b i)‖^2)) (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => Complex.log (connectedVisitWeight b T c z)) 0 =
      (n.factorial:ℂ)*connectedVisitCoefficient b T c n := by
  have h := connected_visit_series b T hT c
  have eq := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n)
    (h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at eq
  rw [div_eq_iff (by exact_mod_cast n.factorial_ne_zero)] at eq
  exact eq.trans (mul_comm ..)

end UV.WilsonCharge

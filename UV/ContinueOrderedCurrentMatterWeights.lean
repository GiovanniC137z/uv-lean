import UV.ContinueOrderedCurrentWordVariation

/-! The return-variable measures support ordinary real connection phases
and polynomially bounded products of differentiated Fourier marks. -/

noncomputable section

open MeasureTheory Finset
open scoped ContinuousMap RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath

theorem continuous_return_connection {n : ℕ} (B : RealConnection) :
    Continuous (fun d : Fin n → OrderedHopStep => (returnPath d).connectionIntegral B) := by
  let P := fun d : Fin n → OrderedHopStep => returnPath d
  have hstep (j : ℕ) : Continuous (fun d => (P d).step j) :=
    (continuous_return_position (j+1)).sub (continuous_return_position j)
  have htime (j : ℕ) : Continuous (fun d => ∫ t in (P d).time j..(P d).time (j+1), B.1 (t,(P d).position j)) := by
    let f := fun d t => B.1 (t,(P d).position j)
    have hf : Continuous (Function.uncurry f) := B.1.continuous.comp
      (continuous_snd.prodMk ((continuous_return_position j).comp continuous_fst))
    have hp (k : ℕ) : Continuous (fun d => ∫ t in (0:ℝ)..(P d).time k, f d t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf (continuous_return_time k)
    have h (d) : (∫ t in (P d).time j..(P d).time (j+1), B.1 (t,(P d).position j)) =
        (∫ t in (0:ℝ)..(P d).time (j+1), f d t) - ∫ t in (0:ℝ)..(P d).time j, f d t := by
      have hc : Continuous (f d) := B.1.continuous.comp (continuous_id.prodMk continuous_const)
      exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
    simpa only [h] using (hp (j+1)).sub (hp j)
  have hhop (j : ℕ) : Continuous (fun d => ∫ r in (0:ℝ)..1,
      B.2 ((P d).time (j+1),(P d).position j+r • (P d).step j) ((P d).step j)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (B.2.continuous.comp (((continuous_return_time (j+1)).comp continuous_fst).prodMk
      (((continuous_return_position j).comp continuous_fst).add (continuous_snd.smul ((hstep j).comp continuous_fst))))).clm_apply
      ((hstep j).comp continuous_fst)
  change Continuous (fun d => ∑ j ∈ range (n+1), (P d).stepConnection B j)
  exact continuous_finset_sum _ fun j _ => (htime j).add (hhop j)

theorem continuous_return_phase {n : ℕ} (q : ℝ) (B : RealConnection) :
    Continuous (fun d : Fin n → OrderedHopStep => (returnPath d).connectionPhase q B) := by
  have h := continuous_return_connection (n := n) B
  unfold connectionPhase
  fun_prop

theorem norm_connection_phase (P : OrderedTwoBandPath) (q : ℝ) (B : RealConnection) :
    ‖P.connectionPhase q B‖ = 1 := by simp [connectionPhase,Complex.norm_exp,Complex.mul_re]

/-- A polynomially bounded complex path insertion. The degree and constant
can depend on the fixed list of probes and on their charge. -/
structure MatterWeight where
  value : (n : ℕ) → (Fin n → OrderedHopStep) → ℂ
  measurable : ∀ n, Measurable (value n)
  degree : ℕ
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ n d, ‖value n d‖ ≤ C * (orderedVertexCost d)^degree

def MatterWeight.one : MatterWeight where
  value := fun _ _ => 1
  measurable := fun _ => measurable_const
  degree := 0
  C := 1
  nonneg := zero_le_one
  bound := by simp

def MatterWeight.mul (A B : MatterWeight) : MatterWeight where
  value := fun n d => A.value n d*B.value n d
  measurable n := (A.measurable n).mul (B.measurable n)
  degree := A.degree+B.degree
  C := A.C*B.C
  nonneg := mul_nonneg A.nonneg B.nonneg
  bound n d := by
    rw [norm_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul (A.bound n d) (B.bound n d) (norm_nonneg _) (mul_nonneg A.nonneg
      (pow_nonneg (zero_le_one.trans (orderedVertexCost_one_le d)) _))

def MatterWeight.add (A B : MatterWeight) : MatterWeight where
  value := fun n d => A.value n d+B.value n d
  measurable n := (A.measurable n).add (B.measurable n)
  degree := A.degree+B.degree
  C := A.C+B.C
  nonneg := add_nonneg A.nonneg B.nonneg
  bound n d := by
    apply (norm_add_le _ _).trans
    rw [add_mul]
    exact add_le_add ((A.bound n d).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (orderedVertexCost_one_le d) (by omega)) A.nonneg))
      ((B.bound n d).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (orderedVertexCost_one_le d) (by omega)) B.nonneg))

def MatterWeight.const (c : ℂ) : MatterWeight where
  value := fun _ _ => c
  measurable := fun _ => measurable_const
  degree := 0
  C := ‖c‖
  nonneg := norm_nonneg _
  bound := by simp

theorem mode_return_bound {n : ℕ} (j : ElectricMark) (d : Fin n → OrderedHopStep) :
    ‖j.current (returnPath d)‖ ≤ orderedVertexCost d := by
  rcases j with ⟨ω,p,m⟩
  let P := returnPath d
  cases m with
  | density =>
    apply (P.density_bound ω p).trans
    apply le_trans _ (orderedVertexCost_pathCost .coulomb d)
    change _ ≤ 8*P.hops*(1+P.length)^2
    apply (div_le_self (by positivity) (by linarith [abs_nonneg ω])).trans
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  | spatial u =>
    apply (P.polarized_bound ω p u).trans
    apply le_trans _ (orderedVertexCost_pathCost .transverse d)
    apply (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
    change 3*(1+P.length)^2 ≤ 9*(1+P.length)^2
    gcongr
    norm_num

/-- Differential along one real probe, assuming a uniform path-polynomial
bound for its line integral. Every Fourier cosine/sine component below
satisfies this from its actual current. -/
def realProbeWeight (q : ℝ) (A : RealConnection)
    (h : ∀ n (d : Fin n → OrderedHopStep), |(returnPath d).connectionIntegral A| ≤ orderedVertexCost d) : MatterWeight where
  value := fun _ d => -Complex.I*(q:ℂ)*((returnPath d).connectionIntegral A:ℂ)
  measurable n := measurable_const.mul (Complex.continuous_ofReal.measurable.comp (continuous_return_connection A).measurable)
  degree := 1
  C := |q|
  nonneg := abs_nonneg _
  bound n d := by simpa only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,pow_one]
    using mul_le_mul_of_nonneg_left (h n d) (abs_nonneg q)

theorem test_bounds (j : ElectricMark) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (d : Fin n → OrderedHopStep) :
    |(returnPath d).connectionIntegral (j.tests a).1| ≤ orderedVertexCost d ∧
    |(returnPath d).connectionIntegral (j.tests a).2| ≤ orderedVertexCost d := by
  let z := Real.exp (-a*‖j.momentum‖) • j.current (returnPath d)
  have hz : ‖z‖ ≤ orderedVertexCost d := by
    rw [show ‖z‖ = Real.exp (-a*‖j.momentum‖)*‖j.current (returnPath d)‖ by
      simp only [z,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg j.momentum]))).trans (mode_return_bound j d)
  simp only [ElectricMark.tests,mode_connection_integral,Complex.reCLM_apply,Complex.imCLM_apply]
  exact ⟨(Complex.abs_re_le_norm z).trans hz,(Complex.abs_im_le_norm z).trans hz⟩

end UV.SectorPlane.OrderedTwoBandPath

import UV.EuclideanLatticeGaussianLimit
import UV.ContinueHeatMaxwellQuotient
import UV.ContinueWilsonGraphHopSum

/-! The nonzero Fourier images of a full four-dimensional charged torus
have a uniform exponentially small sum after a tube estimate. Unit winding
characters allow both periodic and antiperiodic charged traces. -/
noncomputable section
namespace UV.HeatMaxwell
open Real MeasureTheory Filter Set UV.EuclideanLattice UV.SectorPlane
open scoped Topology

local instance windingPlaneMeasurable : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance windingPlaneBorel : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

private theorem int_exponential {c : ℝ} (hc : 0<c) :
    Summable (fun k : ℤ => exp (-(c*|(k:ℝ)|))) := by
  have nat := summable_pow_mul_exp_neg_nat_mul 0 hc
  simp only [pow_zero,one_mul] at nat
  have ab (n : ℕ) : |(n:ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg _)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa only [Int.cast_natCast,ab,neg_mul] using nat
  · simpa only [Int.cast_neg,Int.cast_natCast,abs_neg,ab,neg_mul] using nat

private theorem whole_winding_summable {c : ℝ} (hc : 0<c) :
    Summable (fun z : Index 4 => exp (-(c*‖gridPoint 1 z‖))) := by
  let F := fun (_ : Fin 4) (k : ℤ) => exp (-((c/4)*|(k:ℝ)|))
  have sum := UV.wilson_summable_product (g:=F) (fun _ _ => (exp_pos _).le)
    (fun _ => int_exponential (show 0<c/4 by positivity))
  apply sum.of_nonneg_of_le (fun _ => (exp_pos _).le)
  intro z
  simp only [F,←Real.exp_sum,exp_le_exp,Finset.sum_neg_distrib,←Finset.mul_sum,neg_le_neg_iff]
  have bound (i : Fin 4) : |(z i:ℝ)| ≤ ‖gridPoint 1 z‖ := by
    have hi := PiLp.norm_apply_le (gridPoint 1 z) i
    change ‖1*(z i:ℝ)‖ ≤ _ at hi
    simpa only [one_mul,Real.norm_eq_abs] using hi
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => bound i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  nlinarith only [mul_le_mul_of_nonneg_left h hc.le]

private theorem nonzero_winding {z : Index 4} (hz : z≠0) : 1 ≤ ‖gridPoint 1 z‖ := by
  obtain ⟨i,hi⟩ : ∃ i,z i≠0 := by
    by_contra! h
    exact hz (funext h)
  have hI : 1 ≤ |z i| := by
    have := abs_pos.mpr hi
    omega
  have h : (1:ℝ)≤|(z i:ℝ)| := by exact_mod_cast hI
  have cap := PiLp.norm_apply_le (gridPoint 1 z) i
  change ‖1*(z i:ℝ)‖ ≤ _ at cap
  exact h.trans (by simpa only [one_mul,Real.norm_eq_abs] using cap)

/-- Every translated winding character with norm at most one obeys the
same quantitative estimate whenever the individual Fourier images have
the manuscript's tube decay. The zero winding is the continuum term. -/
theorem charged_winding_error {c R C : ℝ} (hc : 0<c) (hR : 1≤R) (hC : 0≤C)
    (f phase : Index 4→ℂ) (hf : ∀ z, z≠0 → ‖f z‖≤C*exp (-(c*R*‖gridPoint 1 z‖))) (unit : ∀ z, ‖phase z‖≤1) :
    let H := fun z => if z=0 then 0 else phase z*f z
    let K := ∑' z : Index 4, exp (-((c/2)*‖gridPoint 1 z‖))
    Summable (fun z => ‖H z‖) ∧ ‖∑' z,H z‖ ≤ (C*K)*exp (-((c/2)*R)) := by
  classical
  intro H K
  have hc' : 0<c/2 := by positivity
  let D := fun z : Index 4 => exp (-((c/2)*‖gridPoint 1 z‖))
  have summ : Summable D := whole_winding_summable hc'
  let B := C*exp (-((c/2)*R))
  have hB : 0≤B := mul_nonneg hC (exp_pos _).le
  have cap (z : Index 4) : ‖H z‖≤ B*D z := by
    by_cases hz : z=0
    · simp only [H,if_pos hz,norm_zero]
      exact mul_nonneg hB (exp_pos _).le
    · have l := nonzero_winding hz
      have a := mul_nonneg (sub_nonneg.mpr hR) (norm_nonneg (gridPoint 1 z))
      have b := mul_nonneg (show 0≤R by linarith) (sub_nonneg.mpr l)
      have e : -(c*R*‖gridPoint 1 z‖) ≤ -((c/2)*R)-((c/2)*‖gridPoint 1 z‖) := by
        linarith only [mul_nonneg hc.le a,mul_nonneg hc.le b]
      rw [show H z=phase z*f z from if_neg hz,norm_mul]
      calc _ ≤ ‖f z‖ := mul_le_of_le_one_left (norm_nonneg _) (unit z)
           _ ≤ _ := (hf z hz).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) hC)
           _ = B*D z := by dsimp [B,D]; rw [sub_eq_add_neg,exp_add,mul_assoc]
  have absolute := (summ.mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _) cap
  refine ⟨absolute,(norm_tsum_le_tsum_norm absolute).trans ((absolute.tsum_le_tsum cap (summ.mul_left B)).trans_eq ?_)⟩
  rw [tsum_mul_left]
  dsimp only [B,K,D]
  ring

/-- For reciprocal soft transfers of magnitude at least 1/R, an
exponential charged sum error vanishes even after dividing by the two
external soft factors. The continuum term uses both harmonic readouts. -/
theorem sampled_native_soft_limit {m a c C : ℝ} (hm : 0<m) (ha : 0<a) (hc : 0<c) (hC : 0≤C)
    (R t B : ℕ→ℝ) (hR : ∀ j,0<R j) (large : Tendsto R atTop atTop)
    (soft : Tendsto t atTop (𝓝 0)) (grid : ∀ j, (R j)⁻¹ ≤ |t j|) :
    let P := fun s => (4/(2*π)^4)*(∫ k,heatWidthNativeResponse m a k s)*exp (-(2*a*|s|))
    (∀ᶠ j in atTop, |B j-P (t j)| ≤ C*exp (-(c*R j))) →
    Tendsto (fun j => B j/(t j)^2) atTop (𝓝 (heatTransverseSoftCoefficient m a)) ∧
      ∀ᶠ j in atTop, 0<B j/(t j)^2 := by
  intro P rem
  have sample : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨soft,.of_forall fun j =>
    abs_pos.mp ((inv_pos.mpr (hR j)).trans_le (grid j))⟩
  have extmark : Tendsto (fun s : ℝ => exp (-(2*a*|s|))) (𝓝[≠] 0) (𝓝 1) := by
    have h : Continuous (fun s : ℝ => exp (-(2*a*|s|))) := by fun_prop
    simpa using (h.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have cont := (heat_width_divided_limit hm ha extmark).1.comp sample
  have decay : Tendsto (fun j => C*((R j)^2*exp (-(c*R j)))) atTop (𝓝 0) := by
    have e := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) c hc).comp large
    simpa only [Real.rpow_two,Function.comp_def,neg_mul,mul_zero] using e.const_mul C
  have small : Tendsto (fun j => (B j-P (t j))/(t j)^2) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay (.of_forall fun _ => norm_nonneg _)
    filter_upwards [rem] with j err
    have tpos := (inv_pos.mpr (hR j)).trans_le (grid j)
    have sq := pow_le_pow_left₀ (inv_nonneg.mpr (hR j).le) (grid j) 2
    rw [sq_abs,inv_pow] at sq
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (t j)),div_le_iff₀ (sq_pos_of_ne_zero (abs_pos.mp tpos))]
    have lower := (inv_le_iff_one_le_mul₀ (sq_pos_of_pos (hR j))).mp sq
    calc |B j-P (t j)| ≤ C*exp (-(c*R j)) := err
         _ = (C*exp (-(c*R j)))*1 := (mul_one _).symm
         _ ≤ (C*exp (-(c*R j)))*((t j)^2*(R j)^2) :=
           mul_le_mul_of_nonneg_left lower (mul_nonneg hC (exp_pos _).le)
         _ = _ := by ring
  have limit := small.add cont
  simp only [zero_add] at limit
  have result : Tendsto (fun j => B j/(t j)^2) atTop (𝓝 (heatTransverseSoftCoefficient m a)) := by
    apply limit.congr
    intro j
    change (B j-P (t j))/(t j)^2 + P (t j)/(t j)^2 = _
    ring
  exact ⟨result,result.eventually (Ioi_mem_nhds (heatTransverseSoftCoefficient_pos hm ha))⟩

end UV.HeatMaxwell

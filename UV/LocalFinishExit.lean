import UV.LocalFinishStopping
/-! Passage from the finite exit transport on each positive spectral
mode to the charged bilinear on finite test space. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Real Filter
open scoped Topology ENNReal

structure ExitRefinement (a : ℝ) where
  n : ℕ → ℕ
  r : ℕ → ℕ → ℝ
  mesh : ℕ → ℝ
  start : ∀ k, r k 0=0
  mono : ∀ k, Monotone (r k)
  width : ∀ k i,i<n k → r k (i+1)-r k i≤mesh k
  nonneg : ∀ k, 0≤mesh k
  stop : ∀ k,a≤r k (n k)
  far : Tendsto (fun k => r k (n k)) atTop atTop
  fine : Tendsto mesh atTop (𝓝 0)

variable {a : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ExitRefinement a)

def productStep (k : ℕ) (z : ℝ) :=
  ∏ i ∈ Finset.range (p.n k),stepMean μ z (p.r k i) (p.r k (i+1))

theorem exit_limit (hp : ∀ᵐ T ∂μ,0≤T) (ha : 0<a)
    (surv : ∀ v, a<v → μ (Ioi v)=ENNReal.ofReal (a^2/v^2))
    {z : ℝ} (hz : 0<z) : Tendsto (fun k => productStep μ p k z) atTop (𝓝 (exp (-phi μ z))) := by
  have b (k) := exit_error μ hp hz le_rfl ha (p.nonneg k) surv
    (p.r k) (p.n k) (p.start k) (p.mono k) (p.width k) (p.stop k)
  have hq := ((tendsto_pow_atTop (show (2:ℕ)≠0 by norm_num)).comp p.far).const_mul_atTop
    (show (0:ℝ)<4 by norm_num)
  have err : Tendsto (fun k => p.mesh k/(8*z)+a^2/(4*p.r k (p.n k)^2)) atTop (𝓝 0) := by
    simpa using (p.fine.div_const (8*z)).add ((tendsto_const_nhds (x:=a^2)).div_atTop hq)
  have tend := squeeze_zero (f:=fun k => log (productStep μ p k z)+phi μ z)
    (fun k => (b k).1) (fun k => (b k).2) err
  have hpos (k) : 0<productStep μ p k z := by
    apply Finset.prod_pos
    intro i _
    have hi : 0≤p.r k i := (p.start k) ▸ p.mono k (Nat.zero_le i)
    exact (step_bound μ hp hz hi (p.mono k (Nat.le_succ i))).1
  simpa only [add_sub_cancel_right,zero_sub,exp_log (hpos _)] using (tend.sub_const (phi μ z)).rexp

/-- In a spectral basis H is diagonal with entries z and the polar
factor acts as K on the column divided by its positive square root.
Both source vectors and the charged matrix are arbitrary. -/
theorem exit_bilinear {ι : Type} [Fintype ι] (hp : ∀ᵐ T ∂μ,0≤T) (ha : 0<a)
    (surv : ∀ v, a<v → μ (Ioi v)=ENNReal.ofReal (a^2/v^2)) (z : ι → ℝ)
    (hz : ∀ i,0<z i) (L : ℝ) (K : ι → ι → ℂ) (row col : ι → ℂ) :
    Tendsto (fun k => ∑ i,∑ j, row i * (L:ℂ)⁻¹ * K i j / ↑(√(z j)) *
        ↑(productStep μ p k (z j)) * col j) atTop
      (𝓝 (∑ i,∑ j,row i * (L:ℂ)⁻¹ * K i j / ↑(√(z j)) *
        ↑(exp (-phi μ (z j))) * col j)) := by
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro j _
  exact ((exit_limit μ p hp ha surv (hz j)).ofReal.const_mul _).mul_const _

end UV.LocalLaws

import UV.RevisionSpectrumRigidity
import Mathlib.Tactic

/-! A positive massive spectrum that agrees sufficiently closely with a
two-node Stieltjes transform along a single hard sequence has no other support.
The argument recovers the moments of the unknown measure from those samples. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology ENNReal
namespace UV.PhotonJacobi

def nodeTransform (l r u v X : ℝ) := u/(X+l)+v/(X+r)
def transform (ν : Measure ℝ) (X : ℝ) := ∫ s : ℝ,(X+s)⁻¹ ∂ν

private def sample (j : ℕ) (X s : ℝ) := X/(X+s)*s^j

private theorem sample_succ (j : ℕ) {X s : ℝ} (hx : 0<X) (hs : 0≤s) :
    sample (j+1) X s=X*(s^j-sample j X s) := by
  unfold sample
  have := add_pos_of_pos_of_nonneg hx hs
  rw [pow_succ]; field_simp; ring

/-- Recover all five moments. A finite total mass and finite higher moments
of the candidate measure are outputs, including when the candidate is atomic. -/
theorem two_node_moments {ν : Measure ℝ} (hs : ∀ᵐ s ∂ν,0≤s) {l r u v : ℝ}
    (hl : 0≤l) (hr : 0≤r) (hu : 0≤u) (hv : 0≤v) {x : ℕ→ℝ}
    (hx : ∀ n,0<x n) (mono : Monotone x) (top : Tendsto x atTop atTop)
    (hint : ∀ n,Integrable (fun s => (x n+s)⁻¹) ν)
    (err : Tendsto (fun n => (x n)^5*(transform ν (x n)-nodeTransform l r u v (x n))) atTop (𝓝 0)) :
    ∀ j : ℕ,j≤4 → Integrable (fun s : ℝ => s^j) ν ∧
      (∫ s : ℝ,s^j ∂ν)=u*l^j+v*r^j := by
  let ref := fun j X => u*sample j X l+v*sample j X r
  let diff := fun n => transform ν (x n)-nodeTransform l r u v (x n)
  let moments := fun (j : ℕ) => u*l^j+v*r^j
  have ref_limit (j : ℕ) : Tendsto (fun n => ref j (x n)) atTop (𝓝 (moments j)) := by
    simpa [ref,moments,sample] using
      (((UV.RevisionSpectrum.normalizedKernel_tendsto hx top l hl).mul_const (l^j)).const_mul u).add
      (((UV.RevisionSpectrum.normalizedKernel_tendsto hx top r hr).mul_const (r^j)).const_mul v)
  have small (j : ℕ) (hj : j≤4) : Tendsto (fun n => (-(x n))^j*(x n*diff n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => ‖(x n)^5*diff n‖) atTop (𝓝 0) by simpa only [norm_zero] using err.norm)
    filter_upwards [top.eventually_ge_atTop 1] with n hn
    change ‖(-(x n))^j*(x n*diff n)‖≤‖(x n)^5*diff n‖
    simp only [norm_mul,norm_pow,norm_neg,Real.norm_of_nonneg (hx n).le]
    rw [←mul_assoc,←pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by omega)) (norm_nonneg _)
  let C := fun j : ℕ => (∀ n,Integrable (sample j (x n)) ν) ∧
    ∀ n, (∫ s,sample j (x n) s ∂ν)-ref j (x n)=(-(x n))^j*(x n*diff n)
  have recover (j : ℕ) (hj : j≤4) (h : C j) :
      Integrable (fun s : ℝ => s^j) ν ∧ (∫ s : ℝ,s^j ∂ν)=moments j := by
    have lim := (small j hj).add (ref_limit j)
    rw [zero_add] at lim
    have lim' : Tendsto (fun n => ∫ s,sample j (x n) s ∂ν) atTop (𝓝 (moments j)) :=
      lim.congr fun n => by linarith only [h.2 n]
    have nn := hs.mono (fun s h => pow_nonneg h j)
    have sm : AEStronglyMeasurable (fun s : ℝ => s^j) ν := by fun_prop
    have H := UV.RevisionSpectrum.normalizedMoment_lintegral hx mono top hs nn h.1 lim'
    refine ⟨(lintegral_ofReal_ne_top_iff_integrable sm nn).mp (by rw [H]; exact ENNReal.ofReal_ne_top),?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae nn sm,H,ENNReal.toReal_ofReal]
    dsimp [moments]; positivity
  have samples (j : ℕ) (hj : j≤4) : C j := by
    induction j with
    | zero =>
      constructor
      · intro n; change Integrable (fun s => x n/(x n+s)*s^0) ν; simpa [div_eq_mul_inv] using (hint n).const_mul (x n)
      · intro n
        simp [ref,sample,diff,transform,nodeTransform,div_eq_mul_inv,integral_const_mul]
        ring
    | succ j ih =>
      have c := ih (by omega)
      obtain ⟨fe,mom⟩ := recover j (by omega) c
      have recurrence (n : ℕ) : sample (j+1) (x n) =ᵐ[ν] (fun s => x n*(s^j-sample j (x n) s)) :=
        hs.mono fun s h => sample_succ j (hx n) h
      constructor
      · intro n; exact ((fe.sub (c.1 n)).const_mul (x n)).congr (recurrence n).symm
      · intro n
        rw [integral_congr_ae (recurrence n),integral_const_mul,integral_sub fe (c.1 n),mom]
        have left := sample_succ j (hx n) hl
        have right := sample_succ j (hx n) hr
        have prev := c.2 n
        dsimp only [ref,moments] at prev ⊢
        rw [left,right,pow_succ]
        linear_combination -(x n)*prev
  exact fun j hj => recover j hj (samples j hj)

/-- The fourth moment forces the integral of the squared two-node
annihilating polynomial to vanish. The measure can only charge its roots. -/
theorem only_two_nodes {ν : Measure ℝ} (hs : ∀ᵐ s ∂ν,0≤s) {l r u v : ℝ}
    (hl : 0≤l) (hr : 0≤r) (hu : 0≤u) (hv : 0≤v) {x : ℕ→ℝ}
    (hx : ∀ n,0<x n) (mono : Monotone x) (top : Tendsto x atTop atTop)
    (hint : ∀ n,Integrable (fun s => (x n+s)⁻¹) ν)
    (err : Tendsto (fun n => (x n)^5*(transform ν (x n)-nodeTransform l r u v (x n))) atTop (𝓝 0)) :
    ∀ᵐ s ∂ν, s=l ∨ s=r := by
  have mom := two_node_moments hs hl hr hu hv hx mono top hint err
  let c : Fin 5→ℝ := ![l^2*r^2,-2*l*r*(l+r),l^2+4*l*r+r^2,-2*(l+r),1]
  have poly (s : ℝ) : ((s-l)*(s-r))^2=∑ i : Fin 5,c i*s^i.val := by
    simp [c,Fin.sum_univ_succ]; ring
  have hi (i : Fin 5) : Integrable (fun s : ℝ => c i*s^i.val) ν :=
    ((mom i.val (by omega)).1).const_mul _
  have hi' : Integrable (fun s : ℝ => ((s-l)*(s-r))^2) ν := by
    simp_rw [poly]
    exact integrable_finset_sum _ (fun i _ => hi i)
  have hzero : (∫ s : ℝ,((s-l)*(s-r))^2 ∂ν)=0 := by
    simp_rw [poly,integral_finset_sum _ (fun i _ => hi i),integral_const_mul]
    calc (∑ i : Fin 5,c i*(∫ s : ℝ,s^i.val ∂ν)) =
          ∑ i : Fin 5,c i*(u*l^i.val+v*r^i.val) := by
            apply sum_congr rfl; intro i _; rw [(mom i.val (by omega)).2]
         _ = 0 := by simp [c,Fin.sum_univ_succ]; ring
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν (fun s => sq_nonneg ((s-l)*(s-r)))) hi').mp hzero
  filter_upwards [hz] with s h
  simpa [sub_eq_zero] using h

/-- On two distinct nodes the total mass and the first moment determine each
atomic weight. Integrating the affine Lagrange polynomial isolates one atom. -/
theorem node_weight {ν : Measure ℝ} {l r u v : ℝ} (sep : r≠l)
    (support : ∀ᵐ s ∂ν, s=l ∨ s=r)
    (h₀ : Integrable (fun _ : ℝ => (1:ℝ)) ν) (h₁ : Integrable (fun s : ℝ => s) ν)
    (m₀ : (∫ _ : ℝ,(1:ℝ) ∂ν)=u+v) (m₁ : (∫ s : ℝ,s ∂ν)=u*l+v*r) :
    ν.real {l}=u := by
  have den := sub_ne_zero.mpr sep
  have indicator : ({l}:Set ℝ).indicator (1 : ℝ→ℝ) =ᵐ[ν]
      (fun s : ℝ => (r*(1:ℝ)-s)/(r-l)) := by
    filter_upwards [support] with s h
    rcases h with rfl|rfl
    · simp [den]
    · simp [sep]
  calc ν.real {l} = ∫ s,({l}:Set ℝ).indicator (1:ℝ→ℝ) s ∂ν :=
          (integral_indicator_one (measurableSet_singleton l)).symm
       _ = ∫ s,(r*(1:ℝ)-s)/(r-l) ∂ν := integral_congr_ae indicator
       _ = u := by
         rw [integral_div,integral_sub (h₀.const_mul r) h₁,integral_const_mul,m₀,m₁]
         field_simp; ring

end UV.PhotonJacobi

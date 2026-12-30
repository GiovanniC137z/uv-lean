import UV.FermiCuspGap

/-! The zero Fourier mode is separated before estimating the long-time
part of the angular derivative. -/
noncomputable section
open Set Real MeasureTheory
namespace UV.Length

def regular (h t θ : ℝ) := ∑' n, regularMode h t n θ

theorem regular_trace {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (θ : ℝ) :
    HasSum (fun n => regularMode h t n θ) (trace h t θ - mode h t 0 θ) := by
  have e : HasSum (fun n => mode h t n θ) (trace h t θ) := (heat_modes hh ht θ).summable.hasSum
  refine (e.sub (hasSum_ite_eq (0:Grid) (mode h t 0 θ))).congr_fun fun n => ?_
  simp only [regularMode]
  split <;> simp_all only [sub_self,sub_zero]

theorem gap_sum {h : ℝ} (hh : 0 < h) : Summable (priceGap h) :=
  (gauss_grid (by positivity : 0 < 1/(2*h^2))).1.mul_left 4

theorem regular_deriv {h t θ : ℝ} (hh : 0 < h) (ht : 1 ≤ t) (hθ : θ ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (regular h t) (∑' n, regularD h t n θ) θ ∧
    ‖∑' n, regularD h t n θ‖ ≤ ∑' n, priceGap h n := by
  have hD (n : Grid) (x : ℝ) (_ : x ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt (regularMode h t n) (regularD h t n x) x := by
    unfold regularMode regularD
    by_cases hn : n = 0
    · simp only [if_pos hn]
      exact hasDerivAt_const _ _
    simp only [if_neg hn]
    exact mode_deriv h t x n
  have H (n : Grid) (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) := regular_bound hh ht hx n
  have hi := regular_trace hh (zero_lt_one.trans_le ht) θ
  have hs := gap_sum hh
  refine ⟨hasDerivAt_tsum_of_isPreconnected (g:=regularMode h t) (g':=regularD h t)
      hs isOpen_Ioo (convex_Ioo _ _).isPreconnected hD H hθ hi.summable hθ,?_⟩
  have hn := (Summable.of_norm_bounded hs (fun n => H n θ hθ)).norm
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun n => H n θ hθ) hs)

def residual (h l θ t : ℝ) := heat h l 0 θ t - density l t * mode h t 0 θ
def residualD (h l θ t : ℝ) := heatD wave1 h l 0 θ t - density l t * modeD h t 0 θ

theorem residual_deriv {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (l θ : ℝ) :
    HasDerivAt (fun x => residual h l x t) (residualD h l θ t) θ :=
  (heat_derivs hh ht l 0 θ).1.sub ((mode_deriv h t θ 0).const_mul (density l t))

theorem residual_long {h t l θ : ℝ} (hh : 0 < h) (hl : 0 < l) (ht : 1 ≤ t)
    (hθ : θ ∈ Ioo (-1:ℝ) 1) : ‖residualD h l θ t‖ ≤ prefactor l t * ∑' n, priceGap h n := by
  have ht0 := zero_lt_one.trans_le ht
  have hr := regular_deriv hh ht hθ
  have e : (fun x => residual h l x t) = fun x => density l t * regular h t x := by
    funext x
    simp only [residual,heat,regular,(regular_trace hh ht0 x).tsum_eq]
    simp [mul_sub]
  have d := residual_deriv hh ht0 l θ
  rw [e] at d
  rw [d.unique (hr.1.const_mul _),norm_mul,norm_of_nonneg (density_bound hl ht0).1]
  exact mul_le_mul (density_prefactor hl ht0) hr.2 (norm_nonneg _) (by unfold prefactor; positivity)

end UV.Length

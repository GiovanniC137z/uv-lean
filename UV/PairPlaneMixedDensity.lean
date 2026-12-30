import UV.PairPlaneMixedVertexBound

/-! One rooted density for each heat simplex. The mass, shell readouts and alternating Duhamel sign multiply the original source coefficient outside all transfer switches. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}
variable {δ : Type} [Fintype δ]
    (T : Momentum →ₗᵢ[ℝ] WilsonBallSpace δ) (L m : ℝ)

def factor (q : Wave n) (t : ℝ) (j : ℕ) :=
  (-1 : ℂ)^j * (exp (-(m^2)*t) : ℂ) * ∏ i, Diagonal.shell T L (q i)

def demand (q : Wave n) :=
  ∏ i, ‖q i‖ * ‖Diagonal.shell T L (q i)‖

theorem demand_nn (q : Wave n) : 0 ≤ demand T L q := by
  unfold demand; positivity

def density (a : Axes n) (q : Wave n) (t : ℝ) (θ : Times n)
    (u : Times j) (k : Momentum) :=
  factor T L m q t j * vertex a q t θ u k

theorem density_coefficient (a : Axes n) (q : Wave n) (t : ℝ) (u : Times j) (k : Momentum) :
    (∫ θ, density T L m a q t θ u k ∂cube (Fin n)) =
      factor T L m q t j * ∑ y : Split n, (parity y : ℂ) *
        MvPolynomial.coeff (order n) (series a (toggle q y) 1 (gaps t u) k (fun _ => 1)) := by
  unfold density
  rw [integral_const_mul,vertex_integral]

theorem higher_absent (a : Axes n) (q : Wave n) (t : ℝ)
    (u : Times j) (k : Momentum) (h : n < j) (θ : Times n) :
    density T L m a q t θ u k = 0 := by
  have he (v : Word j n) : ¬multilinear v := fun hv => h.not_ge (order_bound hv)
  simp [density,vertex,insertion,he]

theorem factor_norm (q : Wave n) (t : ℝ) (j : ℕ) :
    ‖factor T L m q t j‖ = exp (-(m^2)*t) * ∏ i, ‖Diagonal.shell T L (q i)‖ := by
  rw [factor,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_prod,
    Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le]

theorem density_amount (a : Axes n) (q : Wave n) {t : ℝ} (ht : 0 < t)
    (θ : Times n) (j : ℕ) :
    amount (j:=j) t (density T L m a q t θ) ≤
      ENNReal.ofReal (vertexPrice j n * exp (-(m^2)*t) * (t^n/t^2) * demand T L q) := by
  unfold density
  rw [amount_mul]
  apply (mul_le_mul_of_nonneg_left (vertex_amount j a q ht θ) (zero_le _)).trans_eq
  rw [← ofReal_norm_eq_enorm,← ENNReal.ofReal_mul (norm_nonneg _),
    factor_norm,demand,Finset.prod_mul_distrib]
  congr 1
  ring

end UV.PairPlane.Rooted

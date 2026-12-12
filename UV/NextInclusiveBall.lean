import UV.NextInclusiveSphere

/-! High momentum inclusive ball port in the Neumann interior test space.
D is the scaled derivative L⁻¹∂, R x is x(x+L⁻² H)⁻¹. The proof works throughout
the ambient transverse space, hence on each isometrically embedded four-plane. -/
noncomputable section
namespace UV.Inclusive.Ball
open MeasureTheory Real Set Filter
open scoped Topology ComplexInnerProductSpace

abbrev Mom (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {S E : Type*} [AddCommGroup S] [Module ℂ S]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def wave (Q : Mom n) (i : Fin n) := (Q i : ℂ) * Complex.I
def laplace (D : Fin n → S →ₗ[ℂ] S) (g : S) := ∑ i, -(D i (D i g))

/-- S models smooth interior test functions with inclusion j into normalized L².
There is no generator-domain requirement on the constant state or its modulations. -/
structure Core (n : ℕ) (S E : Type*) [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  D : Fin n → S →ₗ[ℂ] S
  j : S →ₗ[ℂ] E
  M : Mom n → E →ₗ[ℂ] E
  m : Mom n → S →ₗ[ℂ] S
  R : ℝ → E →ₗ[ℂ] E
  unit : E
  norm_unit : ‖unit‖ = 1
  cutoff : ∀ ε : ℝ, 0 < ε → ∃ g, ‖j g - unit‖ < ε
  isometry : ∀ Q u, ‖M Q u‖ = ‖u‖
  compat : ∀ Q g, j (m Q g) = M Q (j g)
  product : ∀ Q i g, D i (m Q g) = m Q (D i g) + wave Q i • m Q g
  contraction : ∀ x, 0 < x → ∀ u, ‖R x u‖ ≤ ‖u‖
  test : ∀ x : ℝ, 0 < x → ∀ g,
    R x ((x:ℂ) • j g + j (laplace D g)) = (x:ℂ) • j g

namespace Core
variable (B : Core n S E)

theorem wave_sq (Q : Mom n) (i : Fin n) :
    wave Q i * wave Q i = - (Q i:ℂ)^2 := by
  rw [←pow_two,wave,mul_pow,Complex.I_sq,mul_neg_one]

def remainder (Q : Mom n) (g : S) (i : Fin n) :=
  -(B.D i (B.D i g)) - (2 * wave Q i) • B.D i g

theorem individual (Q : Mom n) (g : S) (i : Fin n) :
    -(B.D i (B.D i (B.m Q g))) =
      (Q i:ℂ)^2 • B.m Q g + B.m Q (B.remainder Q g i) := by
  rw [B.product, map_add,map_smul, B.product,B.product,smul_add,smul_smul,wave_sq]
  simp only [remainder,map_sub,map_neg,map_smul]
  module

theorem conjugation (Q : Mom n) (g : S) :
    B.j (laplace B.D (B.m Q g)) =
      (‖Q‖^2:ℂ) • B.M Q (B.j g) + B.M Q (∑ i, B.j (B.remainder Q g i)) := by
  have he : ∑ i, (Q i:ℂ)^2 = (‖Q‖^2:ℂ) := by
    rw [←Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  unfold laplace
  simp_rw [B.individual]
  rw [Finset.sum_add_distrib,←Finset.sum_smul,he,←map_sum,map_add,map_smul,
    B.compat,B.compat,map_sum]

def constant (g : S) := ∑ i, (‖B.j (B.D i (B.D i g))‖ + 2*‖B.j (B.D i g)‖)

theorem residual (Q : Mom n) (g : S) :
    ‖B.M Q (∑ i, B.j (B.remainder Q g i))‖ ≤ B.constant g * (1+‖Q‖) := by
  rw [B.isometry,constant,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [remainder,map_sub,map_neg,map_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_smul,norm_mul,wave,norm_mul,Complex.norm_I,Complex.norm_real,
    mul_one,Complex.norm_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right (PiLp.norm_apply_le Q i)
    (norm_nonneg (B.j (B.D i g))), mul_nonneg (norm_nonneg (B.j (B.D i (B.D i g))))
    (norm_nonneg Q),norm_nonneg (B.j (B.D i g))]

theorem tested_bound (Q : Mom n) (hq : 0 < ‖Q‖) (g : S) :
    (2*‖Q‖^2) * ‖B.R (‖Q‖^2) (B.M Q (B.j g)) - (1/2:ℂ) • B.M Q (B.j g)‖ ≤
      B.constant g * (1+‖Q‖) := by
  let x := ‖Q‖^2
  have hx : 0 < x := by unfold x; positivity
  let z := B.M Q (B.j g)
  let w := B.M Q (∑ i, B.j (B.remainder Q g i))
  have hh := B.test x hx (B.m Q g)
  rw [B.conjugation,B.compat,←Complex.ofReal_pow,map_add,map_add,map_smul] at hh
  change (x:ℂ) • B.R x z + ((x:ℂ) • B.R x z + B.R x w) = (x:ℂ) • z at hh
  have hi : ((2*x:ℝ):ℂ) • (B.R x z - (1/2:ℂ) • z) = - B.R x w := by
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
    calc
      _ = ((x:ℂ) • B.R x z + ((x:ℂ) • B.R x z + B.R x w)) - (x:ℂ) • z - B.R x w := by module
      _ = _ := by rw [hh,sub_self,zero_sub]
  have he := congrArg norm hi
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_neg] at he
  exact he.trans_le ((B.contraction x hx w).trans (B.residual Q g))


theorem on_test (g : S) {ε : ℝ} (hε : 0 < ε) (Q : Mom n) (hq : 1 ≤ ‖Q‖)
    (hm : B.constant g / ε < ‖Q‖) :
    ‖B.R (‖Q‖^2) (B.M Q (B.j g)) - (1/2:ℂ) • B.M Q (B.j g)‖ < ε := by
  have hp : 0 < ‖Q‖ := one_pos.trans_le hq
  have he := (div_lt_iff₀ hε).mp hm
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*‖Q‖^2 by positivity)
  refine (B.tested_bound Q hp g).trans_lt ?_
  calc
    _ < ‖Q‖ * ε * (1 + ‖Q‖) := mul_lt_mul_of_pos_right he (by positivity)
    _ ≤ ‖Q‖ * ε * (2 * ‖Q‖) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ Q : Mom n, K < ‖Q‖ →
      ‖B.R (‖Q‖^2) (B.M Q B.unit) - (1/2:ℂ) • B.M Q B.unit‖ < ε := by
  obtain ⟨g,hg⟩ := B.cutoff (ε/4) (by positivity)
  refine ⟨max 1 (B.constant g / (ε/2)),?_⟩
  intro Q hq
  obtain ⟨hq,ht⟩ := max_lt_iff.mp hq
  have hp : 0 < ‖Q‖ := one_pos.trans hq
  let x := ‖Q‖^2
  let v := B.M Q B.unit
  let z := B.M Q (B.j g)
  have hv : ‖z-v‖ < ε/4 := by
    unfold z v
    rw [←map_sub,B.isometry]
    exact hg
  have hd : ‖B.R x v-B.R x z‖ < ε/4 := by
    rw [norm_sub_rev,←map_sub]
    exact (B.contraction x (by unfold x; positivity) _).trans_lt hv
  have hd' : ‖(1/2:ℂ) • z - (1/2:ℂ) • v‖ < ε/4 := by
    rw [←smul_sub,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    linarith
  have hb : ‖B.R x z-(1/2:ℂ) • z‖ < ε/2 :=
    B.on_test g (by positivity) Q hq.le ht
  have h1 := dist_triangle (B.R x v) (B.R x z) ((1/2:ℂ) • v)
  have h2 := dist_triangle (B.R x z) ((1/2:ℂ) • z) ((1/2:ℂ) • v)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at h1 h2
  change ‖B.R x v-(1/2:ℂ) • v‖ < ε
  linarith

theorem port {α : Type*} {l : Filter α} {p : α → Mom n}
    (hp : Tendsto (fun a => ‖p a‖) l atTop) :
    Tendsto (fun a =>
      ⟪B.M (p a) B.unit, B.R (‖p a‖^2) (B.M (p a) B.unit)⟫) l (𝓝 (1/2:ℂ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := B.uniform hε
  filter_upwards [hp.eventually (eventually_gt_atTop K)] with a ha
  let v := B.M (p a) B.unit
  have hv : ‖v‖ = 1 := (B.isometry _ _).trans B.norm_unit
  have he : ⟪v,(1/2:ℂ) • v⟫ = 1/2 := by
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
    simp
  change dist ⟪v,B.R (‖p a‖^2) v⟫ (1/2:ℂ) < ε
  rw [dist_eq_norm,←he,←inner_sub_right]
  apply (norm_inner_le_norm _ _).trans_lt
  rw [hv,one_mul]
  exact hK (p a) ha

theorem embedded_port (T : Mom 4 →ₗᵢ[ℝ] Mom n) :
    Tendsto (fun Q =>
      ⟪B.M (T Q) B.unit,B.R (‖Q‖^2) (B.M (T Q) B.unit)⟫)
        (Bornology.cobounded (Mom 4)) (𝓝 (1/2:ℂ)) := by
  simpa only [T.norm_map] using (B.port (p := fun Q => T Q)
    (show Tendsto (fun Q => ‖T Q‖) (Bornology.cobounded (Mom 4)) atTop by
      simpa only [T.norm_map] using (tendsto_norm_cobounded_atTop (E := Mom 4))))

end Core
end UV.Inclusive.Ball

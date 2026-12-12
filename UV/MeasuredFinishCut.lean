import UV.MeasuredFinishPair
import UV.PauliCutDeficit
import UV.HarmonicExitResolvent

/-! Evaluate the actual chiral Dirac spin density at the two on-shell
vertices. The cut operation used here is the prescribed signed sum
of the per-shift two-body weights. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real RestShell DiracTransfer PauliCut HarmonicExit

def unitRho (m S v : ℝ) := (1+2*(m^2+v)/S)/(12*π^2)*√(1-4*(m^2+v)/S)

theorem dirac_weight {m E v : ℝ} (hm : 0<m) (hE : 0<E) (hv : 0≤v)
    (cut : m^2+v<E^2) (h : ℝ) :
    twistedCut m E v h 0 = unitRho m (4*E^2) v*h^2 := by
  rw [twisted_cut hm hE hv cut, cutPolynomial,unitRho]
  simp only [add_zero,map_zero,mul_zero,zero_sub,Complex.normSq_ofReal]
  rw [show 4*(m^2+v)/(4*E^2)=(m^2+v)/E^2 by ring,←beta, pow_succ (beta m E v) 2,
    beta_sq hE cut.le]
  ring

theorem soft_on_shell {m E v : ℝ} (hm : 0<m) (hE : 0<E) (hv : 0≤v)
    (cut : m^2+v<E^2) (L : ℝ) (loss : ℝ → ℝ) :
    let S := 4*E^2
    let X := -S
    let Δ := -v
    twistedCut m E v (ballMark (L*√(X*(1+X/(4*m^2)+loss (Δ/m^2))))) 0 =
    unitRho m S v * ballMark (L*√(S*(S/(4*m^2)-1-loss (-v/m^2))))^2 := by
  intro S X Δ
  rw [dirac_weight hm hE hv cut,show X*(1+X/(4*m^2)+loss (Δ/m^2)) =
    S*(S/(4*m^2)-1-loss (-v/m^2)) by unfold X Δ; ring]

theorem shifted_pair {m E : ℝ} (hm : 0<m) (hE : m<E) (h : ℝ)
    (g : ℝ → ℝ) (hg : g 0 = 1) (μ : Measure ℝ) :
    let S := 4*E^2
    let I := Ioo (m^2) (S/4-m^2)
    let C := fun v => twistedCut m E v (↑(h*g v)) 0
    C 0 = h^2*unitRho m S 0 ∧
    C 0 - (∫ v in I,C v ∂μ) =
      h^2 * (unitRho m S 0 - ∫ v in I,unitRho m S v*g v^2 ∂μ) := by
  intro S I C
  have hc (v) (hv : 0≤v) (ht : v<S/4-m^2) : C v = h^2*(unitRho m S v*g v^2) := by
    dsimp [C]
    rw [dirac_weight hm (hm.trans hE) hv (by unfold S at ht; linarith)]
    unfold S; ring
  have hz : C 0=h^2*unitRho m S 0 := by
    rw [hc 0 le_rfl (by unfold S; nlinarith),hg]; ring
  refine ⟨hz,?_⟩
  rw [hz,mul_sub,←integral_const_mul]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun v hv => hc v ((sq_nonneg m).trans hv.1.le) hv.2

theorem even_loss_mark (s : ℝ) :
    ballMark (s*√(∫ u in Ioc (0:ℝ) 1,(1-cos (u*0))/u)) = 1 := by simp [ballMark_zero]

theorem positive_light_root {j : ℝ} (hj : 0<j) :
    let r := 2*(1+√(1+j^2))
    r>4 ∧ √(r*(r/4-1))=j ∧ ∀ s>4, √(s*(s/4-1))=j → s=r := by
  intro r
  have h := sq_sqrt (by positivity : 0≤1+j^2)
  have hr : 4<r := by unfold r; nlinarith [sqrt_nonneg (1+j^2),sq_pos_of_pos hj]
  have he : r*(r/4-1)=j^2 := by unfold r; nlinarith
  refine ⟨hr,by rw [he,sqrt_sq hj.le],fun s hs hj' => ?_⟩
  have sq := sq_sqrt (mul_nonneg (show 0≤s by linarith) (show 0≤s/4-1 by linarith))
  rw [hj'] at sq
  have eq : (s-r)*(s+r-4)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by linarith))

theorem probe_zero {L j : ℝ} (hL : 0<L) (hj : 0<j)
    (h : normalBesselJPoisson 124 j = 0) (f : ℝ → ℝ) :
    let X := L⁻¹^2*j^2
    ballMark (L*√X)^2 * f X = 0 := by
  intro X
  have hx : L*√X=j := by
    unfold X; rw [←mul_pow,sqrt_sq (by positivity)]; field_simp
  rw [hx,ballMark,(normal_shell_poisson_formula (Fin 248) (by simp)).2 _
      (by rw [Ne,EuclideanSpace.single_eq_zero_iff]; exact hj.ne')]
  simp [EuclideanSpace.norm_single,abs_of_pos hj]
  norm_num
  simp [h]

set_option maxRecDepth 4096 in
theorem tiny_constant :
    ((2:ℝ)^124 * Nat.factorial 124 / 1875^124)^2 < 1/10^322 := by
  rw [show 322=161+161 from rfl,pow_add]
  norm_num [Nat.factorial]

end UV.MeasuredFinish

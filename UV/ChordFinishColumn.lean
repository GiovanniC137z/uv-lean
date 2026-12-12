import UV.ChordFinishDerivative

/-! Differentiation of the entire incoming mode column in the position
Hilbert space. Both moving endpoints are retained before applying Bessel. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.SectorPlane.WilsonKernel
open scoped ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {d m : ℝ}

variable (hd : 0<d) (b : Background)
abbrev Cell (h : 0<d) := Lp ℂ 2 (cellVolume (boxBasis h))
def incoming (h : 0<d) (k : TorusMode) : Cell h := cellMode (boxBasis h) (boxMomentum d k)
theorem incoming_unit : Orthonormal ℂ (incoming hd) := relative_chord_box_orthonormal hd

def wave (n : ℕ) (e : ℝ) (i j : Fin 4) (k : TorusMode) (x : V) :=
  normalizedWave (boxBasis hd) (boxMomentum d k) x * fourierMark n b.σ e b.A x (boxMomentum d k) i j

def budget (n : ℕ) (K : ℝ) (i j : Fin 4) (q : V) :=
  cost n i j * scale b K^(n+15) * normalPacketWeight q

theorem wave_bound (n : ℕ) (e K : ℝ) (he : ‖e‖ ≤ K) (i j : Fin 4) (k : TorusMode) :
    ∀ᵐ x ∂cellVolume (boxBasis hd), ‖wave hd b n e i j k x‖ ≤
      budget b n K i j (boxMomentum d k)*‖incoming hd k x‖ := by
  filter_upwards [cellMode_coe (boxBasis hd) (boxMomentum d k)] with x hx
  rw [wave,norm_mul,mul_comm,incoming,hx]
  exact mul_le_mul_of_nonneg_right (bound b n i j K e he x _) (norm_nonneg _)

theorem mem (n : ℕ) (e : ℝ) (i j : Fin 4) (k : TorusMode) :
    MemLp (wave hd b n e i j k) 2 (cellVolume (boxBasis hd)) :=
  (Lp.memLp (incoming hd k)).of_le_mul (((show Measurable
    (normalizedWave (boxBasis hd) (boxMomentum d k)) by unfold normalizedWave phase; fun_prop).mul
      (fourier_meas b n e (boxMomentum d k) i j)).aestronglyMeasurable)
    (wave_bound hd b n e ‖e‖ le_rfl i j k)

def col (n : ℕ) (e : ℝ) (i j : Fin 4) (k : TorusMode) : Cell hd :=
  (mem hd b n e i j k).toLp _

theorem col_bound (n : ℕ) (e K : ℝ) (he : ‖e‖ ≤ K) (i j : Fin 4) (k : TorusMode) :
    ‖col hd b n e i j k‖ ≤ budget b n K i j (boxMomentum d k) := by
  have h : ‖col hd b n e i j k‖ ≤ budget b n K i j (boxMomentum d k)*‖incoming hd k‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(mem hd b n e i j k).coeFn_toLp,wave_bound hd b n e K he i j k] with x hx hx'
    rwa [col,hx]
  rwa [(incoming_unit hd).norm_eq_one,mul_one] at h

theorem col_deriv (n : ℕ) (e : ℝ) (i j : Fin 4) (k : TorusMode) :
    HasDerivAt (fun t => col hd b n t i j k) (col hd b (n+1) e i j k) e := by
  let K := ‖e‖+1
  let q := boxMomentum d k
  let C := budget b (n+2) K i j q
  let F := fun a t => col hd b a t i j k
  have hc : 0≤C := (norm_nonneg _).trans
    (col_bound hd b (n+2) e K (le_add_of_nonneg_right zero_le_one) i j k)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsBigO.trans_isLittleO _ (Asymptotics.isLittleO_pow_id (by decide : 1<2))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) (show (0:ℝ)<1 by norm_num)] with a ha
  rw [Metric.mem_closedBall,dist_zero_right] at ha
  suffices ‖F n (e+a)-F n e-a • F (n+1) e‖ ≤ C*‖a‖^2*‖incoming hd k‖ by
    rw [(incoming_unit hd).norm_eq_one,mul_one] at this
    simpa only [norm_pow] using this
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have eq r t : (F r t : V → ℂ) =ᵐ[cellVolume (boxBasis hd)] wave hd b r t i j k :=
    (mem hd b r t i j k).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (F n (e+a)-F n e) (a • F (n+1) e),
    Lp.coeFn_sub (F n (e+a)) (F n e), Lp.coeFn_smul a (F (n+1) e),
    eq n (e+a), eq n e, eq (n+1) e, cellMode_coe (boxBasis hd) q] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  let f := fun r t => fourierMark r b.σ t b.A x q i j
  have hx := remainder (f n) (f (n+1)) (f (n+2)) (fun t => fourier_deriv b n t x q i j)
    (fun t => fourier_deriv b (n+1) t x q i j) (e:=e) ha hc (fun t ht => bound b (n+2) i j K t ht x q)
  simp only [h₁,h₂,h₃,h₄,h₅,h₆,Pi.sub_apply,Pi.smul_apply]
  let w := normalizedWave (boxBasis hd) q x
  change ‖w*f n (e+a)-w*f n e-a • (w*f (n+1) e)‖ ≤ _
  rw [←mul_sub,←mul_smul_comm,←mul_sub,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _ ) |>.trans_eq (by
    change _ = _ * ‖cellMode (boxBasis hd) q x‖; rw [h₇])

open scoped ComplexInnerProductSpace

theorem col_agrees (e : ℝ) (i j : Fin 4) (k l : TorusMode) :
    ⟪incoming hd l,col hd b 0 e i j k-col hd b 0 0 i j k⟫ =
      relativeFourierBlock hd b.hs e b.ha.continuous l k i j := by
  rw [L2.inner_def,relative_chord_fourier_entry]
  apply integral_congr_ae
  filter_upwards [cellMode_coe (boxBasis hd) (boxMomentum d l),
    Lp.coeFn_sub (col hd b 0 e i j k) (col hd b 0 0 i j k),
    (mem hd b 0 e i j k).coeFn_toLp,(mem hd b 0 0 i j k).coeFn_toLp] with x hl hs he hz
  rw [RCLike.inner_apply,hs,Pi.sub_apply,incoming,hl,col,he,col,hz,
    relative_chord_unfolded_column hd b.hs.1 e b.ha.continuous x k i j]
  simp only [wave,fourierMark,marked,pow_zero,one_mul,mul_sub]
  ring

end UV.RelativeSoft.Chord

import UV.ParityAnalyticPoisson
import UV.ParityAnalyticBranch

/-! The actual matrix phase is a vertical boundary limit almost
everywhere. On the spacelike ray the two trace logarithms are
adjoints. Their imaginary parts cancel exactly, which removes the
negative spectral half-line from the Poisson representation. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped NNReal
variable {n : ℕ} (G : Covariance n)

def normalized (z : ℂ) := ((-2/Real.pi:ℝ):ℂ)*paritySymbol G z

theorem normalized_im (z : ℂ) :
    (normalized G z).im=(-2)*(paritySymbol G z).im/Real.pi := by
  simp only [normalized,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  ring

theorem normalized_bound : InStrip (normalized G) n := by
  intro z hz
  rw [normalized_im]
  exact parity_bound G hz

theorem normalized_plane (x y : ℝ) :
    AtHeight (normalized G) x y=G.interior (-x) y := by
  simp [AtHeight,normalized_im,paritySymbol,Covariance.interior]

theorem normalized_diff (ha : Holomorphic G) : UpperAnalytic (normalized G) :=
  fun _ hz => (symbol_diff G ha hz).const_mul _

theorem root_on_axis {x : ℝ} (hx : 0<x) :
    (sheet x).im<0 ∧ conj (sheet x)= -sheet x := by
  have hv : rootReal (-x) 0=0 := by
    simp [rootReal,Real.sqrt_sq_eq_abs,abs_of_pos hx]
  have hw : rootReal x 0=Real.sqrt x := by
    rw [rootReal,zero_pow (by decide : 2≠0),add_zero,Real.sqrt_sq_eq_abs,abs_of_pos hx,
      show (x+x)/2=x by ring]
  constructor
  · simp [sheet,root,hw,Real.sqrt_pos.mpr hx]
  apply Complex.ext <;> simp [sheet,root,hv]

theorem axis_cont {x : ℝ} (hx : 0<x) : ContinuousAt (paritySymbol G) (x:ℂ) := by
  have hl := (root_on_axis hx).1
  have hu : 0<(-sheet x).im := by simpa using hl
  have hs : Positive (G.G (sheet x)) := by
    rw [lower_branch G hl]
    exact adjoint_positive _ (G.sign _ (by simpa using hl))
  have hr := (trace_cont (clear_sign (.inr hs))).comp (f:=G.G ∘ sheet)
    ((lower_cont G hl).comp (f:=sheet) sheet_cont.continuousAt)
  have hp := (trace_cont (clear_sign (.inl (G.sign _ hu)))).comp (f:=G.G ∘ fun z => -sheet z)
    ((upper_cont G hu).comp (f:=fun z => -sheet z) sheet_cont.neg.continuousAt)
  exact (hr.add hp).div_const 2

theorem axis_real {x : ℝ} (hx : 0<x) : (paritySymbol G x).im=0 := by
  obtain ⟨hl,he⟩ := root_on_axis hx
  have hu : 0<(-sheet x).im := by simpa using hl
  change ((traceLog (G.G (sheet x))+traceLog (G.G (-sheet x)))/2).im=0
  rw [lower_branch G hl,he,trace_reflect _ (G.sign _ hu)]
  simp

theorem phase_negative {v : ℝ} (hv : v<0) : G.phase v=0 := by
  have hx := neg_pos.mpr hv
  apply G.phase_at
  have hc : ContinuousAt (normalized G) ((-v:ℝ):ℂ) :=
    continuousAt_const.mul (axis_cont G hx)
  have ht : ContinuousAt (AtHeight (normalized G) (-v)) 0 := by
    have he : ContinuousAt (normalized G) (((-v:ℝ):ℂ)+(0:ℝ)*I) := by simpa using hc
    exact Complex.continuous_im.continuousAt.comp (he.comp
      (f:=fun y : ℝ => ((-v:ℝ):ℂ)+y*I) (by fun_prop))
  have hz : AtHeight (normalized G) (-v) 0=0 := by
    rw [AtHeight]
    simp only [Complex.ofReal_zero,zero_mul,add_zero,normalized_im,axis_real G hx,mul_zero,zero_div]
  have hp := ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [hz] at hp
  simpa only [show AtHeight (normalized G) (-v)=G.interior v from funext fun y => by
    rw [normalized_plane,neg_neg]] using hp

variable (ha : Holomorphic G)
include ha

theorem phase_limit :
    ∀ᵐ x,Tendsto (AtHeight (normalized G) x) (𝓝[>] (0:ℝ)) (𝓝 (G.phase (-x))) := by
  have hn : InStrip (normalized G) ((n:ℝ≥0):ℝ) := by
    simpa using normalized_bound G
  obtain ⟨A,_,hA⟩ := boundary (normalized_diff G ha) hn
  filter_upwards [hA] with x hx
  have he : AtHeight (normalized G) x=G.interior (-x) := funext (normalized_plane G x)
  rw [he] at hx ⊢
  rw [G.phase_at hx]
  exact hx

theorem phase_ae :
    ∀ᵐ v,Tendsto (G.interior v) (𝓝[>] (0:ℝ)) (𝓝 (G.phase v)) := by
  filter_upwards [affine_ae (phase_limit G ha) 0 (show (-1:ℝ)≠0 by norm_num)] with v hv
  simpa only [neg_one_mul,zero_add,show AtHeight (normalized G) (-v)=G.interior v from
    funext fun y => by rw [normalized_plane,neg_neg],neg_neg] using hv

theorem phase_poisson (x : ℝ) {y : ℝ} (hy : 0<y) :
    (∫ t,cauchy t*G.phase (-(x+y*t)))= -2*(paritySymbol G ((x:ℂ)+(y:ℂ)*I)).im := by
  rw [poisson (normalized_diff G ha) (normalized_bound G) (phase_limit G ha) x hy,
    AtHeight,normalized_im]
  field_simp

end UV.ParityFinish

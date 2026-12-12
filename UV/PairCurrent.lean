import UV.RelativePairTail

/-! The continued first mark of a straight relative Wilson chord, contracted
with arbitrary external spinors. The direction can have either metric sign.
All contractions here are on the one sector plane of the input symbol. -/
noncomputable section
namespace UV.RelativePair
open Real MeasureTheory

/-- For the chosen direction, K is the momentum component and Q the squared
length of the direction. D and G are slash and gamma matrix elements. -/
theorem mark (a k₂ K Q : ℝ) (D G : ℂ) :
    HasDerivAt (fun z : ℂ => Complex.exp (a*(k₂ + 2*K*z + Q*z^2)) * (D+z*G))
      (exp (a*k₂) * (G + 2*(a:ℂ)*K*D)) 0 := by
  have h := ((((hasDerivAt_id (0:ℂ)).const_mul (2*(K:ℂ))).const_add (k₂:ℂ)).add
    (((hasDerivAt_id (0:ℂ)).pow 2).const_mul (Q:ℂ))).const_mul (a:ℂ)
  convert h.cexp.mul (((hasDerivAt_id (0:ℂ)).mul_const G).const_add D) using 1
  simp [Complex.ofReal_exp]
  ring

/-- k=t p+(t-1)p', with p²=p'²=m² and 2 p·p'=S−2m². -/
theorem on_shell (m S t : ℝ) (B u v : ℂ) (hu : u=m*B) (hv : v= -m*B) :
    t^2*m^2+(t-1)^2*m^2+t*(t-1)*(S-2*m^2)=m^2-S*t*(1-t) ∧
    t*u+(t-1)*v=m*B ∧ u+v=0 := by
  subst u v
  exact ⟨by ring,by ring,by ring⟩

def insertion (a m S d P : ℝ) (G B : ℂ) (t : ℝ) :=
  (exp (a*(m^2-S*t*(1-t))):ℂ) *
    (G + 2*(a:ℂ)*((d/2+(t-1/2)*P:ℝ):ℂ)*((m:ℂ)*B))

theorem pairing (a m S d P : ℝ) (G B : ℂ) :
    (∫ t in (0:ℝ)..1, insertion a m S d P G B t) =
      magnetic m a S * (G+(a:ℂ)*m*d*B) := by
  let f := insertion a m S d P G B
  have hf : Continuous f := by unfold f insertion; fun_prop
  have h := intervalIntegral.integral_comp_sub_left f (a:=0) (b:=1) 1
  rw [sub_self,sub_zero] at h
  have point : (fun t => f t + f (1-t)) =
      fun t => (kernel (a*S) t : ℂ) * (2*(exp (a*m^2):ℂ)*(G+(a:ℂ)*m*d*B)) := by
    funext t
    unfold f insertion kernel
    rw [show a*(m^2-S*(1-t)*(1-(1-t)))=a*(m^2-S*t*(1-t)) by ring,
      show a*(m^2-S*t*(1-t))=a*m^2+ -(a*S)*t*(1-t) by ring,exp_add]
    push_cast
    ring
  have eq := intervalIntegral.integral_add (μ:=volume) (g:=fun t => f (1-t)) (hf.intervalIntegrable 0 1)
    ((show Continuous fun t : ℝ => f (1-t) from hf.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1)
  rw [point,h,intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal] at eq
  unfold magnetic chord
  rw [Complex.ofReal_mul]
  unfold f at eq
  linear_combination (-1/2:ℂ)*eq

theorem conserved (a m S e : ℝ) (h B u v : ℂ) (hu : u=m*B) (hv : v= -m*B) :
    (e*h) * (∫ t in (0:ℝ)..1, insertion a m S (m^2-m^2) S (u+v) B t) = 0 := by
  rw [pairing,hu,hv]
  simp

theorem threshold (m a : ℝ) : electric m a (4*m^2) = magnetic m a (4*m^2) := by
  unfold electric;ring

theorem elastic (m a : ℝ) : magnetic m a 0 * (1+2*a*m^2) = exp (a*m^2)*(1+2*a*m^2) := by
  simp [magnetic,chord,kernel]

theorem rescale (e m a S z : ℝ) : density (e*z) m a S = z^2*density e m a S := by
  unfold density;ring

end UV.RelativePair

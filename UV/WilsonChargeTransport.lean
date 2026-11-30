import UV.WilsonChargeSection

/-! The two signed Wilson translations are inverse unitaries of the same
measured interval. Their finite Fourier compressions are adjoint contractions. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Matrix UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexConjugate ComplexInnerProductSpace
private abbrev M := normalizedTorusVolume
private instance right_invariant : M.IsAddRightInvariant := by
  unfold M normalizedTorusVolume
  infer_instance

theorem phase_mark_zero_conj (e t : ℝ) : conj (phaseMark 0 e t) = phaseMark 0 e (-t) := by
  change conj (_^0*Complex.exp ((e:ℂ)*(-Complex.I*(t:ℂ)))) =
    _^0*Complex.exp ((e:ℂ)*(-Complex.I*((-t:ℝ):ℂ)))
  simp [←Complex.exp_conj]

private theorem link_mem {X : Torus→ℝ} (hX : Measurable X) (a : Torus) (e : ℝ)
    (f : WilsonTorusL2) : MemLp (fun x => phaseMark 0 e (X x)*f (x+a)) 2 M := by
  have h := (Lp.memLp f).comp_measurePreserving (measurePreserving_add_right M a)
  refine h.mono ?_ (.of_forall fun x => ?_)
  · change AEStronglyMeasurable (fun x => ((-Complex.I*(X x:ℂ))^0 *
        Complex.exp ((e:ℂ)*(-Complex.I*(X x:ℂ))))*f (x+a)) M
    fun_prop
  · simp only [norm_mul,phase_mark_norm,pow_zero,one_mul]
    exact le_rfl

private def linkValue {X : Torus→ℝ} (hX : Measurable X) (a : Torus) (e : ℝ)
    (f : WilsonTorusL2) : WilsonTorusL2 := (link_mem hX a e f).toLp _

theorem axis_displacement_sub (j : Fin 4) (t h : ℝ) :
    wilsonAxisDisplacement j (t-h) = wilsonAxisDisplacement j t-wilsonAxisDisplacement j h := by
  ext1 i
  by_cases hi : j=i
  · subst i; simp [wilsonAxisDisplacement]
  · simp [wilsonAxisDisplacement,Pi.single_eq_of_ne (Ne.symm hi)]

theorem axis_displacement_neg (j : Fin 4) (h : ℝ) :
    wilsonAxisDisplacement j (-h) = -wilsonAxisDisplacement j h := by
  simpa [wilsonAxisDisplacement] using axis_displacement_sub j 0 h

/-- Signed line integral of the physical connection along the stated
coordinate unit, lifted to a real interval before projection to the torus. -/
def photonInterval (b : Torus→ℝ) (j : Fin 4) (h : ℝ) (x : Torus) :=
  ∫ t in (0:ℝ)..h, b (x+wilsonAxisDisplacement j t)

theorem photon_interval_reverse (b : Torus→ℝ) (j : Fin 4) (h : ℝ) (x : Torus) :
    photonInterval b j (-h) x = -photonInterval b j h (x-wilsonAxisDisplacement j h) := by
  let f := fun t => b (x+wilsonAxisDisplacement j t)
  have eq (t : ℝ) : b (x-wilsonAxisDisplacement j h+wilsonAxisDisplacement j t)=f (t-h) := by
    dsimp only [f]; rw [axis_displacement_sub]; congr 1; abel
  simp only [photonInterval,eq]
  rw [intervalIntegral.integral_comp_sub_right,zero_sub,sub_self,intervalIntegral.integral_symm]

/-- Real-charge parallel transport along one torus interval, acting on
the full torus L² before projecting onto any collection of modes. -/
def linkIsometry {X : Torus→ℝ} (hX : Measurable X) (a : Torus) (e : ℝ) :
    WilsonTorusL2 →ₗᵢ[ℂ] WilsonTorusL2 where
  toFun := linkValue hX a e
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(link_mem hX a e (f+g)).coeFn_toLp,Lp.coeFn_add (linkValue hX a e f) (linkValue hX a e g),
      (link_mem hX a e f).coeFn_toLp,(link_mem hX a e g).coeFn_toLp,
      (measurePreserving_add_right M a).quasiMeasurePreserving.ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [show linkValue hX a e (f+g) x=_ from h1,h2,Pi.add_apply,show linkValue hX a e f x=_ from h3,
      show linkValue hX a e g x=_ from h4,h5,Pi.add_apply,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(link_mem hX a e (c • f)).coeFn_toLp,Lp.coeFn_smul c (linkValue hX a e f),
      (link_mem hX a e f).coeFn_toLp,(measurePreserving_add_right M a).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    rw [RingHom.id_apply,show linkValue hX a e (c • f) x=_ from h1,h2,Pi.smul_apply,
      show linkValue hX a e f x=_ from h3,h4,Pi.smul_apply]
    simp only [smul_eq_mul]; ring
  norm_map' f := by
    change ‖(link_mem hX a e f).toLp _‖=‖f‖
    rw [Lp.norm_toLp,Lp.norm_def]
    congr 1
    apply Eq.trans _ (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) (measurePreserving_add_right M a))
    apply eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    simp [phase_mark_norm]

theorem link_action {X : Torus→ℝ} (hX : Measurable X) (a : Torus) (e : ℝ) (f : WilsonTorusL2) :
    ⇑(linkIsometry hX a e f) =ᵐ[M] fun x => phaseMark 0 e (X x)*f (x+a) :=
  (link_mem hX a e f).coeFn_toLp

/-- The integral of the reversed oriented photon interval samples the
forward integral at the translated starting point, with reversed sign. -/
def reverseInterval (a : Torus) (X : Torus→ℝ) (x : Torus) : ℝ := -X (x-a)

theorem reverse_interval_measurable {X : Torus→ℝ} (hX : Measurable X) (a : Torus) :
    Measurable (reverseInterval a X) := (hX.comp (measurable_id.sub_const a)).neg

theorem reverse_link_left {X : Torus→ℝ} (hX : Measurable X) (a : Torus) (e : ℝ) (f : WilsonTorusL2) :
    linkIsometry (reverse_interval_measurable hX a) (-a) e (linkIsometry hX a e f)=f := by
  apply Lp.ext
  filter_upwards [link_action (reverse_interval_measurable hX a) (-a) e (linkIsometry hX a e f),
    (measurePreserving_add_right M (-a)).quasiMeasurePreserving.ae (link_action hX a e f)] with x hx hy
  rw [hx,hy,neg_add_cancel_right,reverseInterval,sub_eq_add_neg,←phase_mark_zero_conj,←mul_assoc,
    mul_comm (conj _) _,Complex.mul_conj,←Complex.sq_norm,phase_mark_norm]
  simp

theorem reverse_link_right {X : Torus→ℝ} (hX : Measurable X) (a : Torus) (e : ℝ) (f : WilsonTorusL2) :
    linkIsometry hX a e (linkIsometry (reverse_interval_measurable hX a) (-a) e f)=f := by
  apply Lp.ext
  filter_upwards [link_action hX a e (linkIsometry (reverse_interval_measurable hX a) (-a) e f),
    (measurePreserving_add_right M a).quasiMeasurePreserving.ae (link_action (reverse_interval_measurable hX a) (-a) e f)] with x hx hy
  rw [hx,hy,reverseInterval,add_sub_cancel_right,←phase_mark_zero_conj,←mul_assoc,Complex.mul_conj,
    ←Complex.sq_norm,phase_mark_norm]
  simp

/-- This is the Fourier element of the very same L² isometry. -/
theorem link_fourier {X : Torus→ℝ} (hX : Measurable X)
    (hp : ∀ n : ℕ,MemLp (fun x => |X x|^n) 2 M) (k l : TorusMode) (j : Fin 4) (a e : ℝ) :
    inner ℂ (wilsonFourierMode k) (linkIsometry hX (wilsonAxisDisplacement j a) e (wilsonFourierMode l)) =
      hopElement k l j a (phaseLp hX hp 0 e) := by
  let v := wilsonAxisDisplacement j a
  rw [hopElement_eq_integral,L2.inner_def]
  apply integral_congr_ae
  have R : ⇑(phaseLp hX hp 0 e) =ᵐ[M] fun x => phaseMark 0 e (X x) := MemLp.coeFn_toLp _
  filter_upwards [link_action hX v e (wilsonFourierMode l),R,
    (torusCharacter k).coeFn_toLp (p:=2) (𝕜:=ℂ) M,
    (measurePreserving_add_right M v).quasiMeasurePreserving.ae ((torusCharacter l).coeFn_toLp (p:=2) (𝕜:=ℂ) M)] with x hx hf hk hl
  change inner ℂ (wilsonFourierMode k x) (linkIsometry hX v e (wilsonFourierMode l) x) = _
  rw [hx,hf,show wilsonFourierMode k x=_ from hk,
    show wilsonFourierMode l (x+v)=_ from hl,RCLike.inner_apply,mul_comm]

/-- Fourier coefficients of a single oriented link, compressed onto the
specified set of modes. -/
def linkMatrix {ι : Type*} (mode : ι → TorusMode) {X : Torus→ℝ}
    (hX : Measurable X) (a : Torus) (e : ℝ) : Matrix ι ι ℂ := fun i k =>
  inner ℂ (wilsonFourierMode (mode i)) (linkIsometry hX a e (wilsonFourierMode (mode k)))

theorem reverse_link_matrix {ι : Type*} (mode : ι → TorusMode) {X : Torus→ℝ}
    (hX : Measurable X) (a : Torus) (e : ℝ) :
    linkMatrix mode (reverse_interval_measurable hX a) (-a) e = (linkMatrix mode hX a e)ᴴ := by
  ext i k
  simp only [linkMatrix,conjTranspose_apply,Complex.star_def,inner_conj_symm]
  have hh := (linkIsometry hX a e).inner_map_map
    (wilsonFourierMode (mode i)) (linkIsometry (reverse_interval_measurable hX a) (-a) e (wilsonFourierMode (mode k)))
  rw [reverse_link_right] at hh
  exact hh.symm

private theorem mode_sum_norm {ι : Type*} [Fintype ι] (mode : ι → TorusMode)
    (inject : Function.Injective mode) (v : ι→ℂ) :
    ‖∑ i, v i • wilsonFourierMode (mode i)‖^2=∑ i,‖v i‖^2 := by
  have orth := wilson_modes_orthonormal.comp mode inject
  have h := congrArg Complex.re (orth.inner_sum v v Finset.univ)
  change (inner ℂ _ _).re = _ at h
  refine (norm_sq_eq_re_inner (𝕜:=ℂ) _).trans ?_
  change (inner ℂ (∑ i,v i • wilsonFourierMode (mode i)) (∑ i,v i • wilsonFourierMode (mode i))).re = _
  have q (z : ℂ) : (conj z*z).re=‖z‖^2 := by
    rw [mul_comm,Complex.mul_conj,←Complex.sq_norm,Complex.ofReal_re]
  simpa only [Function.comp_apply,Complex.re_sum,q] using h

/-- The compression is contractive for every input superposition, with
the actual spatial Wilson phase and arbitrary real charge. -/
theorem link_matrix_contraction {ι : Type*} [Fintype ι] (mode : ι→TorusMode) (inject : Function.Injective mode)
    {X : Torus→ℝ} (hX : Measurable X) (a : Torus) (e : ℝ) (v : ι→ℂ) :
    ∑ i, ‖((linkMatrix mode hX a e).mulVec v) i‖^2 ≤ ∑ i, ‖v i‖^2 := by
  let F := ∑ i, v i • wilsonFourierMode (mode i)
  let U := linkIsometry hX a e
  have entry (i : ι) : (linkMatrix mode hX a e).mulVec v i =
      inner ℂ (wilsonFourierMode (mode i)) (U F) := by
    simp only [F,map_sum,map_smul,inner_sum,inner_smul_right,mulVec,dotProduct,linkMatrix]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  simp_rw [entry]
  have b := (wilson_modes_orthonormal.comp mode inject).sum_inner_products_le (s:=Finset.univ) (U F)
  rw [U.norm_map,mode_sum_norm mode inject v] at b
  exact b

end UV.WilsonCharge

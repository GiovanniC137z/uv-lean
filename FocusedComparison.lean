import UV.ParityFinishBoundary
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Analytic matrix trace logarithm through repeated eigenvalues.
The enumeration used to compute the trace need not vary continuously.
Instead use the closed projection of the compact space of all root lists
of bounded norm. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

def Clear (A : Mat n) : Prop := ∀ i,eigen A i∈slitPlane

theorem clear_sign {A : Mat n} (h : Negative A ∨ Positive A) : Clear A := by
  intro i
  exact Or.inr (h.elim (fun ha => ((im_sign A i).1 ha).ne)
    (fun ha => ((im_sign A i).2 ha).ne'))

theorem trace_unordered {A : Mat n} {f : Fin n → ℂ}
    (h : roots f=A.charpoly.roots) : ∑ i,Complex.log (f i)=traceLog A := by
  have hs (g : Fin n → ℂ) :
      ((roots g).map Complex.log).sum=∑ i,Complex.log (g i) := by
    change ((List.ofFn g).map Complex.log).sum=_
    rw [List.map_ofFn,List.sum_ofFn]
    rfl
  rw [← hs,h,←roots_eigen,hs,traceLog]

theorem eigen_norm (A : Mat n) (i : Fin n) : ‖eigen A i‖ ≤ ‖A‖ := by
  letI : Nonempty (Fin n) := ⟨i⟩
  apply spectrum.norm_le_norm_of_mem
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (in_roots A i)

theorem exp_traceLog {A : Mat n} (h : Clear A) : Complex.exp (traceLog A)=A.det := by
  rw [traceLog,Complex.exp_sum,Matrix.det_eq_prod_roots_charpoly,←roots_eigen]
  have hh (i : Fin n) (_ : i∈Finset.univ) : Complex.exp (Complex.log (eigen A i))=eigen A i :=
    Complex.exp_log (slitPlane_ne_zero (h i))
  rw [Finset.prod_congr rfl hh]
  change _=(List.ofFn (eigen A)).prod
  rw [List.prod_ofFn]

theorem clear_roots {A : Mat n} (h : Clear A) {f : Fin n → ℂ}
    (hf : roots f=A.charpoly.roots) (i : Fin n) : f i∈slitPlane := by
  have hh : f i∈roots (eigen A) := by rw [roots_eigen,←hf];simp [roots]
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp (show f i∈List.ofFn (eigen A) from hh)
  exact hj ▸ h j

theorem good_lists {U : Set ℂ} (hu : IsOpen U) :
    IsOpen {f : Fin n → ℂ | (∀ i,f i∈slitPlane) ∧ ∑ i,Complex.log (f i)∈U} := by
  rw [isOpen_iff_mem_nhds]
  intro f hf
  obtain ⟨h1,h2⟩ := hf
  have h : ContinuousAt (fun g : Fin n → ℂ => ∑ i,Complex.log (g i)) f :=
    tendsto_finset_sum (f:=fun i (g : Fin n → ℂ) => Complex.log (g i)) _ fun i _ =>
      ((Complex.differentiableAt_log (h1 i)).continuousAt.comp (continuous_apply i).continuousAt)
  have hi : ∀ᶠ g : Fin n → ℂ in 𝓝 f,∀ i,g i∈slitPlane :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (isOpen_slitPlane.eventually_mem (h1 i))
  exact (hi.and (h.eventually (hu.eventually_mem h2)))

theorem trace_cont {A : Mat n} (ha : Clear A) : ContinuousAt traceLog A := by
  rw [ContinuousAt,tendsto_def]
  intro U hu
  obtain ⟨V,hv,ho,hA⟩ := mem_nhds_iff.mp hu
  let K := Metric.closedBall (0:ℂ) (‖A‖+1)
  haveI : CompactSpace (↥K) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Y := fun z : Mat n × (Fin n → ↥K) => fun i => (z.2 i).val
  let bad : Set (Mat n × (Fin n → ↥K)) := {z |
    (∀ t,(Matrix.scalar _ t-z.1).det=∏ i,(t-Y z i)) ∧
    ¬((∀ i,Y z i∈slitPlane) ∧ ∑ i,Complex.log (Y z i)∈V)}
  have hb : IsClosed bad := by
    have hf : Continuous Y := by unfold Y;fun_prop
    simp only [bad,setOf_and]
    apply IsClosed.inter
    · simp only [setOf_forall]
      apply isClosed_iInter
      intro t
      apply isClosed_eq
      · exact (continuous_const.sub continuous_fst).matrix_det
      · exact continuous_finset_prod _ fun i _ => continuous_const.sub ((continuous_apply i).comp hf)
    exact (good_lists ho).isClosed_compl.preimage hf
  have hx : A∉Prod.fst '' bad := by
    rintro ⟨⟨B,f⟩,⟨hd,he⟩,rfl⟩
    have hz := (det_eq_iff B (fun i => (f i).val)).mp hd
    exact he ⟨clear_roots ha hz,by rw [trace_unordered hz];exact hA⟩
  have hlt : ∀ᶠ B in 𝓝 A,‖B‖<‖A‖+1 := (continuousAt_id (x:=A)).norm.eventually
    (gt_mem_nhds (by linarith : ‖A‖<‖A‖+1))
  filter_upwards [hlt,(isClosedMap_fst_of_compactSpace _ hb).isOpen_compl.mem_nhds hx] with B hB hh
  apply hv
  by_contra hn
  let f : Fin n → ↥K := fun i => ⟨eigen B i,by
    rw [show K=Metric.closedBall (0:ℂ) (‖A‖+1) by rfl,Metric.mem_closedBall,dist_zero_right]
    exact (eigen_norm B i).trans hB.le⟩
  exact hh ⟨(B,f),⟨(det_eq_iff B (eigen B)).mpr (roots_eigen B),fun h => hn h.2⟩,rfl⟩

end UV.ParityFinish

end

/-! The local trace logarithm is holomorphic as a function of the
entries, even when distinct flavor matrices fail to commute. Its
exponential and its adjoint branch are determined without an
eigenvector basis. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {n : ℕ} {A : ℂ → Mat n} {x : ℂ}

theorem trace_reflect (M : Mat n) (hm : Negative M) :
    traceLog Mᴴ=conj (traceLog M) := by
  let g := fun i => conj (eigen M i)
  have hr : roots g=Mᴴ.charpoly.roots := by
    apply (det_eq_iff _ _).mp
    intro z
    have hs : (Matrix.scalar (Fin n) (conj z))ᴴ=Matrix.scalar (Fin n) z := by
      ext i j
      by_cases h : i=j
      · subst j;simp [Matrix.scalar_apply]
      simp [Matrix.scalar_apply,Matrix.diagonal_apply,h,Ne.symm h]
    have he := congrArg (conj : ℂ → ℂ) ((det_eq_iff _ _).mpr (roots_eigen M) (conj z))
    change star (Matrix.scalar (Fin n) (conj z)-M).det=_ at he
    rw [← Matrix.det_conjTranspose,Matrix.conjTranspose_sub,hs] at he
    simpa only [map_prod,map_sub,starRingEnd_self_apply,g] using he
  rw [←trace_unordered hr,traceLog,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Complex.log_conj _ (ne_of_lt ((Complex.arg_neg_iff.mpr
    ((im_sign M i).1 hm)).trans Real.pi_pos))

theorem det_diff (h : ∀ i j,DifferentiableAt ℂ (fun z => A z i j) x) :
    DifferentiableAt ℂ (fun z => (A z).det) x := by
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.mul (differentiableAt_const _)
  exact DifferentiableAt.fun_finset_prod fun i _ => h _ _

theorem lift_exp_diff {f : ℂ → ℂ} (hf : ContinuousAt f x)
    (he : DifferentiableAt ℂ (fun z => Complex.exp (f z)) x) : DifferentiableAt ℂ f x := by
  let w := fun z => f z-f x
  have hw : w x=0 := sub_self _
  have hc : ContinuousAt w x := hf.sub continuousAt_const
  have hb : ∀ᶠ z in 𝓝 x,(w z).im∈Ioo (-Real.pi) Real.pi :=
    (Complex.continuous_im.continuousAt.comp hc).eventually
      (Ioo_mem_nhds (by simp [hw,Real.pi_pos]) (by simp [hw,Real.pi_pos]))
  have hd : DifferentiableAt ℂ (fun z => Complex.exp (w z)) x := by
    simp only [w,Complex.exp_sub]
    exact he.div_const _
  have hh := hd.clog (by simp [hw,Complex.one_mem_slitPlane])
  apply (hh.add_const (f x)).congr_of_eventuallyEq
  filter_upwards [hb] with z hz
  rw [Complex.log_exp hz.1 hz.2.le]
  exact (sub_add_cancel _ _).symm

theorem trace_diff (hc : ContinuousAt A x)
    (h : ∀ i j,DifferentiableAt ℂ (fun z => A z i j) x)
    (hn : ∀ᶠ z in 𝓝 x,Clear (A z)) :
    DifferentiableAt ℂ (fun z => traceLog (A z)) x :=
  lift_exp_diff ((trace_cont hn.self_of_nhds).comp hc)
    ((det_diff h).congr_of_eventuallyEq (hn.mono fun _ hz => exp_traceLog hz))

end UV.ParityFinish

end

/-! The analytic sheet on the upper half-plane uses exactly the
fourth-quadrant root of the parity-even spectral variable. The sign
of the pole prescription on the charged sector plane is untouched. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def sheet (z : ℂ) := root (-z.re) z.im

theorem sheet_cont : Continuous sheet := by
  have he (z : ℂ) : sheet z =
      (rootReal (-z.re) z.im:ℂ) - (rootReal z.re z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [sheet,root]
  rw [show sheet=_ from funext he]
  unfold rootReal
  fun_prop

theorem sheet_below {z : ℂ} (h : 0<z.im) : (sheet z).im<0 :=
  (root_quadrant _ h).2

theorem sheet_square {z : ℂ} (h : 0<z.im) : -(sheet z ^ 2)=z := by
  rw [sheet,root_square _ h]
  simp

theorem above {z : ℂ} (h : 0<z.im) : ∀ᶠ w in 𝓝 z,0<w.im :=
  Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h)

theorem below {z : ℂ} (h : z.im<0) : ∀ᶠ w in 𝓝 z,w.im<0 :=
  Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h)

theorem sheet_diff {z : ℂ} (hz : 0<z.im) : DifferentiableAt ℂ sheet z := by
  have hne {w : ℂ} (hw : 0<w.im) : sheet w+sheet z≠0 := by
    intro h
    have hh := congrArg Complex.im h
    rw [Complex.add_im,Complex.zero_im] at hh
    linarith [sheet_below hz,sheet_below hw]
  have h : HasDerivAt sheet (-(sheet z+sheet z)⁻¹) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun w => -(sheet w+sheet z)⁻¹) (𝓝[≠] z) (𝓝 (-(sheet z+sheet z)⁻¹)) :=
      (((sheet_cont.continuousAt.add continuousAt_const).inv₀ (hne hz)).neg).continuousWithinAt
    refine ht.congr' ?_
    filter_upwards [(above hz).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw h
    have h0 : w-z≠0 := sub_ne_zero.mpr h
    have hs : sheet w+sheet z≠0 := hne hw
    rw [slope_def_field]
    field_simp
    linear_combination (sheet_square hw) - (sheet_square hz)
  exact h.differentiableAt

def Holomorphic {n : ℕ} (G : Covariance n) : Prop :=
  ∀ z : ℂ,0<z.im → ∀ i j,DifferentiableAt ℂ (fun t => G.G t i j) z

variable {n : ℕ} (G : Covariance n)

theorem lower_branch {z : ℂ} (h : z.im<0) : G.G z=(G.G (conj z))ᴴ := by
  simpa using G.reflect (conj z) (by simpa using h)

theorem upper_cont {z : ℂ} (h : 0<z.im) : ContinuousAt G.G z :=
  (G.upper.continuousAt (above h))

theorem lower_cont {z : ℂ} (h : z.im<0) : ContinuousAt G.G z := by
  have he : G.G =ᶠ[𝓝 z] fun t => (G.G (conj t))ᴴ := (below h).mono fun _ ht => lower_branch G ht
  exact (((continuous_id (X:=Mat n)).matrix_conjTranspose.continuousAt.comp
    ((upper_cont G (z:=conj z) (by simpa using h)).comp
      Complex.continuous_conj.continuousAt))).congr_of_eventuallyEq he

theorem upper_log (ha : Holomorphic G) {z : ℂ} (h : 0<z.im) :
    DifferentiableAt ℂ (fun w => traceLog (G.G w)) z :=
  trace_diff (upper_cont G h) (ha z h)
    ((above h).mono fun w hw => clear_sign (.inl (G.sign w hw)))

theorem lower_log (ha : Holomorphic G) {z : ℂ} (h : z.im<0) :
    DifferentiableAt ℂ (fun w => traceLog (G.G w)) z := by
  have hu := (upper_log G ha (z:=conj z) (by simpa using h)).conj_conj
  rw [starRingEnd_self_apply] at hu
  apply hu.congr_of_eventuallyEq
  filter_upwards [below h] with w hw
  rw [lower_branch G hw,trace_reflect _ (G.sign (conj w) (by simpa using hw))]
  rfl

def paritySymbol (z : ℂ) := G.psi (-z.re) z.im

theorem symbol_diff (ha : Holomorphic G) {z : ℂ} (hz : 0<z.im) :
    DifferentiableAt ℂ (paritySymbol G) z := by
  have h := sheet_diff hz
  have hh : 0<(-sheet z).im := by simpa using sheet_below hz
  exact (((lower_log G ha (sheet_below hz)).comp z h).add
    ((upper_log G ha hh).comp z h.neg)).div_const 2

theorem parity_bound {z : ℂ} (h : 0<z.im) :
    |(-2)*(paritySymbol G z).im/Real.pi|≤n := G.interior_bound _ h

end UV.ParityFinish

end

/-! An explicit conformal change of variables for the Poisson
formula. The circle is parametrized by twice the arctangent so
the point at infinity has no finite parameter. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open Metric
def cay (w : ℂ) : ℂ := I*(1-w)/(1+w)
def angle (t : ℝ) : ℝ := 2*Real.arctan t
def cauchy (t : ℝ) : ℝ := (1+t^2)⁻¹

theorem cay_denom {w : ℂ} (hw : ‖w‖<1) : 1+w≠0 := by
  intro h
  have hh : w= -1 := by linear_combination h
  simp [hh] at hw

theorem cay_above {w : ℂ} (hw : ‖w‖<1) : 0<(cay w).im := by
  have hh : (cay w).im=(1-‖w‖^2)/Complex.normSq (1+w) := by
    rw [cay,div_im,←Complex.normSq_eq_norm_sq w]
    simp only [add_re,add_im,sub_re,sub_im,one_re,one_im,mul_re,mul_im,I_re,I_im]
    rw [Complex.normSq_apply w]
    ring
  rw [hh]
  exact div_pos (by nlinarith [norm_nonneg w]) (Complex.normSq_pos.mpr (cay_denom hw))

theorem cay_diff {z : ℂ} (h : 1+z≠0) : DifferentiableAt ℂ cay z := by
  unfold cay
  fun_prop

theorem circle_code (t : ℝ) :
    circleMap 0 1 (angle t) * (1-(t:ℂ)*I)=1+(t:ℂ)*I := by
  let w := (Real.arctan t:ℂ)*I
  have he : circleMap 0 1 (angle t) = Complex.exp w*Complex.exp w := by
    rw [←Complex.exp_add]
    simp only [circleMap,angle,w,Complex.ofReal_one,zero_add,one_mul,Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring_nf
  have hu : Real.sqrt (1+t^2)≠0 := by positivity
  have hc : (Real.sqrt (1+t^2))^2=1+t^2 := Real.sq_sqrt (by positivity)
  rw [he]
  apply Complex.ext <;>
    simp only [w,mul_re,mul_im,sub_re,sub_im,add_re,add_im,I_re,I_im,one_re,one_im,
      ofReal_re,ofReal_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im,Real.sin_arctan,Real.cos_arctan] <;>
    field_simp <;> ring_nf <;> nlinarith [congrArg (fun x : ℝ => t*x) hc]

theorem circle_away (t : ℝ) : 1+circleMap 0 1 (angle t)≠0 := by
  intro h
  have hf := circle_code t
  have hg : circleMap 0 1 (angle t) = -1 := by linear_combination h
  rw [hg] at hf
  have hh : (2:ℂ)=0 := by linear_combination -hf
  exact two_ne_zero hh

theorem cay_circle (t : ℝ) : cay (circleMap 0 1 (angle t))=t := by
  rw [cay,div_eq_iff (circle_away t)]
  have h := circle_code t
  have hi : I^2= -1 := I_sq
  linear_combination -I * h - (t:ℂ)*(1+circleMap 0 1 (angle t))*hi

def liftPoint (x y a : ℝ) (z : ℂ) := (x:ℂ)+(a:ℂ)*I+(y:ℂ)*cay z

theorem lifted_above {y a : ℝ} (x : ℝ) (hy : 0<y) (ha : 0<a) {z : ℂ}
    (hz : ‖z‖<1) : 0<(liftPoint x y a z).im := by
  simp only [liftPoint,add_im,mul_im,ofReal_re,ofReal_im,I_im,zero_mul,add_zero,zero_add,mul_one]
  exact add_pos ha (mul_pos hy (cay_above hz))

theorem lift_zero (x y a : ℝ) : liftPoint x y a 0 = (x:ℂ)+((y+a:ℝ):ℂ)*I := by
  simp [liftPoint,cay]
  ring

theorem lift_circle (x y a t : ℝ) :
    liftPoint x y a (circleMap 0 1 (angle t)) = ((x+y*t:ℝ):ℂ)+(a:ℂ)*I := by
  rw [liftPoint,cay_circle,Complex.ofReal_add,Complex.ofReal_mul]
  ring

end UV.ParityFinish

end

/-! Push the full-circle angular average through the stereographic
parameter. All integrals are Lebesgue integrals. The omitted endpoint
has measure zero. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open Metric Real

theorem angle_deriv (t : ℝ) : HasDerivAt angle (2*cauchy t) t :=
  (Real.hasDerivAt_arctan' t).const_mul 2

theorem angle_range : angle '' (univ : Set ℝ) = Ioo (-Real.pi) Real.pi := by
  ext t
  constructor
  · rintro ⟨s,_,rfl⟩
    have h := Real.arctan_mem_Ioo s
    exact ⟨by unfold angle;linarith [h.1],by unfold angle;linarith [h.2]⟩
  intro h
  obtain ⟨s,hs⟩ := show t/2∈range Real.arctan by
    rw [Real.range_arctan]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨s,trivial,?_⟩
  rw [angle,hs]
  ring

theorem angular_transform (g : ℝ → ℝ) :
    (∫ t in -Real.pi..Real.pi,g t)=2*(∫ t,cauchy t * g (angle t)) := by
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s:=univ) (f:=angle) (f':=fun t => 2*cauchy t) MeasurableSet.univ
    (fun x _ => (angle_deriv x).hasDerivWithinAt) (fun _ _ _ _ h =>
      mul_le_mul_of_nonneg_left (Real.arctan_mono h) (by norm_num)) g
  rw [angle_range,setIntegral_univ] at he
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi≤Real.pi),
    ←integral_Ioo_eq_integral_Ioc,he]
  simp only [smul_eq_mul,mul_assoc,integral_const_mul]

theorem circle_stereo (f : ℂ → ℝ) (r : ℝ) :
    (∫ t,cauchy t * f (circleMap 0 r (angle t)))=Real.pi*Real.circleAverage f 0 r := by
  rw [Real.circleAverage_eq_integral_add (-Real.pi),
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 r θ))]
  rw [zero_add,show 2*Real.pi + -Real.pi=Real.pi by ring,
    angular_transform (fun θ => f (circleMap 0 r θ)),smul_eq_mul]
  field_simp

def AtHeight (F : ℂ → ℂ) (x y : ℝ) : ℝ := (F ((x:ℂ)+(y:ℂ)*I)).im

def UpperAnalytic (F : ℂ → ℂ) := ∀ z : ℂ,0<z.im → DifferentiableAt ℂ F z

theorem upper_comp {F : ℂ → ℂ} (hf : UpperAnalytic F) {y a : ℝ}
    (x : ℝ) (hy : 0<y) (ha : 0<a) {z : ℂ} (hz : ‖z‖<1) :
    DifferentiableAt ℂ (F ∘ liftPoint x y a) z := by
  apply (hf _ (lifted_above x hy ha hz)).comp
  exact differentiableAt_const _ |>.add ((cay_diff (cay_denom hz)).const_mul _)

theorem disk_mean {F : ℂ → ℂ} (hf : UpperAnalytic F) {y a r : ℝ}
    (x : ℝ) (hy : 0<y) (ha : 0<a) (hr : |r|<1) :
    (∫ t,cauchy t * (F (liftPoint x y a (circleMap 0 r (angle t)))).im)=
      Real.pi*AtHeight F x (y+a) := by
  let g := F ∘ liftPoint x y a
  have hg : ∀ z∈closedBall (0:ℂ) |r|,DifferentiableAt ℂ g z := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact upper_comp hf x hy ha (hz.trans_lt hr)
  have hi : CircleIntegrable g 0 r := by
    apply ContinuousOn.circleIntegrable'
    exact fun z hz => (hg _ (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  change (∫ t,cauchy t*(Complex.imCLM ∘ g) (circleMap 0 r (angle t)))=_
  rw [circle_stereo,Complex.imCLM.circleAverage_comp_comm hi,
    circleAverage_of_differentiable_on hg]
  simp only [g,Function.comp_apply,lift_zero,Complex.imCLM_apply,AtHeight]

end UV.ParityFinish

end

/-! A bounded imaginary part has its full Poisson representation
above every positive horizontal line. No existence of a real-axis
boundary value is used here. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def InStrip (F : ℂ → ℂ) (C : ℝ) := ∀ z : ℂ,0<z.im → |(F z).im|≤C
variable {F : ℂ → ℂ} {C : ℝ} (hf : UpperAnalytic F) (hb : InStrip F C)

theorem cauchy_pos (t : ℝ) : 0<cauchy t := by unfold cauchy;positivity

theorem cauchy_cont : Continuous cauchy := by
  have hz (t : ℝ) : 1+t^2≠0 := by positivity
  exact (continuous_const.add (continuous_id.pow 2)).inv₀ hz

theorem cauchy_int : Integrable cauchy := integrable_inv_one_add_sq
theorem cauchy_mass : (∫ t,cauchy t)=Real.pi := integral_univ_inv_one_add_sq

theorem cauchy_mul {x : ℝ} (h : |x|≤C) (t : ℝ) : ‖cauchy t*x‖ ≤ cauchy t*C := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (cauchy_pos t)]
  exact mul_le_mul_of_nonneg_left h (cauchy_pos t).le

include hf in
theorem horizontal_cont {y : ℝ} (hy : 0<y) : Continuous (fun x => AtHeight F x y) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hl := hf ((x:ℂ)+(y:ℂ)*I) (by simpa using hy)
  exact Complex.continuous_im.continuousAt.comp (hl.continuousAt.comp
    (Complex.continuous_ofReal.continuousAt.add continuousAt_const))

include hb in
theorem horizontal_bound {y : ℝ} (hy : 0<y) (x : ℝ) : |AtHeight F x y|≤C :=
  hb ((x:ℂ)+(y:ℂ)*I) (by simpa using hy)

include hf in
theorem disk_limit (x : ℝ) {y a : ℝ} (ha : 0<a) (t : ℝ) :
    Tendsto (fun r => (F (liftPoint x y a (circleMap 0 r (angle t)))).im)
      (𝓝[<] (1:ℝ)) (𝓝 (AtHeight F (x+y*t) a)) := by
  have hw : 0<(liftPoint x y a (circleMap 0 1 (angle t))).im := by
    rw [lift_circle]
    simpa using ha
  have h : ContinuousAt (liftPoint x y a) (circleMap 0 1 (angle t)) :=
    continuousAt_const.add ((cay_diff (circle_away t)).continuousAt.const_mul _)
  have ht : Continuous (fun r => circleMap 0 r (angle t)) := by unfold circleMap;fun_prop
  have hl := Complex.continuous_im.continuousAt.comp
    ((hf _ hw).continuousAt.comp (h.comp (ht.continuousAt (x:=1))))
  simpa only [Function.comp_def,lift_circle,AtHeight] using
    (hl.continuousWithinAt (s:=Iio 1) : ContinuousWithinAt _ _ _)

include hf hb in
theorem line_poisson {y a : ℝ} (x : ℝ) (hy : 0<y) (ha : 0<a) :
    (∫ t,cauchy t * AtHeight F (x+y*t) a)=Real.pi*AtHeight F x (y+a) := by
  let M := fun r t => cauchy t*(F (liftPoint x y a (circleMap 0 r (angle t)))).im
  have hR : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ),|r|<1 := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ r in 𝓝[<] (1:ℝ),-1<r from mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (-1:ℝ)<1)))] with r hr hl
    exact abs_lt.mpr ⟨hl,hr⟩
  have hz {r : ℝ} (hr : |r|<1) (t : ℝ) : ‖circleMap 0 r (angle t)‖<1 := by
    rw [norm_circleMap_zero];exact hr
  have hm : ∀ᶠ r in 𝓝[<] (1:ℝ),AEStronglyMeasurable (M r) volume := by
    filter_upwards [hR] with r hr
    have hc : Continuous (fun t => circleMap 0 r (angle t)) :=
      (continuous_circleMap _ _).comp (by unfold angle;fun_prop)
    apply Continuous.aestronglyMeasurable
    rw [continuous_iff_continuousAt]
    intro t
    exact cauchy_cont.continuousAt.mul (Complex.continuous_im.continuousAt.comp
      ((upper_comp hf x hy ha (hz hr t)).continuousAt.comp hc.continuousAt))
  have ht : Tendsto (fun r => ∫ t,M r t) (𝓝[<] (1:ℝ))
      (𝓝 (∫ t,cauchy t * AtHeight F (x+y*t) a)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => cauchy t*C)
      hm ?_ (cauchy_int.mul_const C) ?_
    · filter_upwards [hR] with r hr
      exact .of_forall fun t => cauchy_mul (hb _ (lifted_above x hy ha (hz hr t))) _
    exact .of_forall fun t => tendsto_const_nhds.mul (disk_limit hf x ha t)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (hR.mono fun _ hr => (disk_mean hf x hy ha hr).symm))

end UV.ParityFinish

end


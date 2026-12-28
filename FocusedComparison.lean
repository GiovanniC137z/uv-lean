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
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.OpenMapping
import UV.ParityFinishOptical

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
      ((Complex.differentiableAt_log (h1 i)).continuousAt.comp (f:=fun g : Fin n → ℂ => g i) (continuous_apply i).continuousAt)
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
    rintro ⟨⟨B,f⟩,⟨hd,he⟩,hB⟩
    change B=A at hB
    subst B
    have hz := (det_eq_iff A (fun i => (f i).val)).mp hd
    exact he ⟨clear_roots ha hz,(trace_unordered hz).symm ▸ hA⟩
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
      simp [Matrix.scalar_apply,h,Ne.symm h]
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
  fun_prop (disch:=assumption)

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
    integral_Ioc_eq_integral_Ioo,he]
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
  exact Complex.continuous_im.continuousAt.comp (hl.continuousAt.comp (f:=fun v : ℝ => (v:ℂ)+y*I)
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
    ((hf _ hw).continuousAt.comp (f:=fun r => liftPoint x y a (circleMap 0 r (angle t)))
      (h.comp (f:=fun r => circleMap 0 r (angle t)) (ht.continuousAt (x:=1))))
  simpa only [Function.comp_def,lift_circle,AtHeight] using
    (hl.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1)))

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
      (continuous_circleMap _ _).comp (continuous_const.mul Real.continuous_arctan)
    apply Continuous.aestronglyMeasurable
    rw [continuous_iff_continuousAt]
    intro t
    exact cauchy_cont.continuousAt.mul (Complex.continuous_im.continuousAt.comp
      ((upper_comp hf x hy ha (hz hr t)).continuousAt.comp (f:=fun u => circleMap 0 r (angle u)) hc.continuousAt))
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

/-! Bounded horizontal slices admit a subsequence of primitives
converging everywhere to a Lipschitz function. The compactness
argument only needs convergence on the countable dense set of
rational points. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped NNReal
variable {C : ℝ≥0}

def primitive (g : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x,g t

theorem primitive_deriv {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (primitive g) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

theorem primitive_lip {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ x,|g x|≤C) :
    LipschitzWith C (primitive g) := by
  apply lipschitzWith_of_nnnorm_deriv_le (𝕜:=ℝ)
    (fun x => (primitive_deriv hg x).differentiableAt)
  intro x
  rw [(primitive_deriv hg x).deriv]
  exact (show ‖g x‖ ≤ (C:ℝ) by rw [Real.norm_eq_abs];exact h x)

theorem lip_subseq (P : ℕ → ℝ → ℝ) (hp : ∀ j,LipschitzWith C (P j))
    (h0 : ∀ j,P j 0=0) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ),StrictMono φ ∧ LipschitzWith C A ∧
      ∀ x,Tendsto (fun j => P (φ j) x) atTop (𝓝 (A x)) := by
  let f := fun j (q : ℚ) => P j q
  let K := fun q : ℚ => Metric.closedBall (0:ℝ) (C*|(q:ℝ)|)
  have hc : IsCompact (Set.pi univ K) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hk (j : ℕ) : f j∈Set.pi univ K := by
    intro q _
    change dist (P j q) 0 ≤ C*|(q:ℝ)|
    simpa only [h0,Real.dist_eq,sub_zero] using (hp j).dist_le_mul (q:ℝ) 0
  obtain ⟨a,_,φ,hφ,ha⟩ := hc.tendsto_subseq hk
  have hh (x : ℝ) : CauchySeq (fun j => P (φ j) x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ := ε / (3*((C:ℝ)+1))
    have hd : 0<δ := by unfold δ;positivity
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show x<x+δ from lt_add_of_pos_right _ hd)
    have hq : dist x (q:ℝ)<δ := by rw [Real.dist_eq,abs_of_neg (by linarith : x-(q:ℝ)<0)];linarith
    have hq' (j : ℕ) : dist (P j x) (P j q)<ε/3 := by
      apply ((hp j).dist_le_mul _ _).trans_lt
      have hh : dist x (q:ℝ)*(3*((C:ℝ)+1))<ε := (lt_div_iff₀ (by positivity)).mp hq
      nlinarith [dist_nonneg (x:=x) (y:=(q:ℝ))]
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp
      (tendsto_pi_nhds.mp ha q).cauchySeq (ε/3) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have ht : dist (P (φ m) q) (P (φ n) q)<ε/3 := hN m hm n hn
    exact (dist_triangle4 _ (P (φ m) q) (P (φ n) q) _).trans_lt
      (by rw [dist_comm (P (φ n) q)];linarith [hq' (φ m),hq' (φ n)])
  choose A hA using fun x => cauchySeq_tendsto_of_complete (hh x)
  refine ⟨φ,A,hφ,LipschitzWith.of_dist_le_mul fun x y => ?_,hA⟩
  exact le_of_tendsto ((hA x).dist (hA y)) (.of_forall fun j => (hp (φ j)).dist_le_mul x y)

def height (j : ℕ) := 1/(j+1:ℝ)
theorem height_pos (j : ℕ) : 0<height j := by unfold height;positivity

theorem height_zero : Tendsto height atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall height_pos⟩

theorem horizontal_subseq {F : ℂ → ℂ} (hf : UpperAnalytic F) (hb : InStrip F C) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ),StrictMono φ ∧ LipschitzWith C A ∧
      ∀ x,Tendsto (fun j => primitive (fun v => AtHeight F v (height (φ j))) x) atTop (𝓝 (A x)) := by
  apply lip_subseq _ (fun j => primitive_lip (horizontal_cont hf (height_pos j))
    (horizontal_bound hb (height_pos j)))
  intro j
  simp [primitive]

end UV.ParityFinish

end

/-! Integration by parts for the Cauchy kernel against a primitive
of at most linear growth. The boundary terms at both infinities
are estimated directly. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def rate (t : ℝ) := -(2*t)/(1+t^2)^2

theorem rate_deriv (t : ℝ) : HasDerivAt cauchy (rate t) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_add 1).inv (by change 1+t^2≠0; positivity)
  simpa [cauchy,rate] using h

theorem rate_cont : Continuous rate := by
  unfold rate
  fun_prop (disch:=first | positivity | intro t;positivity)

variable {C : ℝ} {B : ℝ → ℝ}

theorem rate_bound {t : ℝ} (hc : 0≤C) (hb : |B t|≤C*|t|) :
    ‖rate t * B t‖ ≤ cauchy t*(2*C) := by
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans ?_
  rw [rate,abs_div,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (show 0<(1+t^2)^2 by positivity),cauchy]
  have he : (2*|t|)*(C*|t|)=2*C*t^2 := by
    rw [show 2*|t| * (C*|t|)=2*C*|t|^2 by ring,sq_abs]
  rw [div_mul_eq_mul_div,he]
  field_simp
  nlinarith

theorem rate_int (hc : 0≤C) (h : Continuous B) (hb : ∀ t,|B t|≤C*|t|) :
    Integrable (fun t => rate t * B t) :=
  (cauchy_int.mul_const (2*C)).mono' (rate_cont.mul h).aestronglyMeasurable
    (.of_forall fun t => rate_bound hc (hb t))

theorem kernel_end {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop)
    (hc : 0≤C) (hb : ∀ t,|B t|≤C*|t|) :
    Tendsto (cauchy * B) l (𝓝 0) := by
  have he : Tendsto (fun t => C/|t|) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with t ht
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (cauchy_pos t)]
  refine (mul_le_mul_of_nonneg_left (hb t) (cauchy_pos t).le).trans ?_
  rw [cauchy]
  field_simp
  nlinarith [sq_abs t,show C*|t|^2=C*t^2 by rw [sq_abs]]

theorem primitive_kernel {g : ℝ → ℝ} (hc : 0≤C) (hg : Continuous g)
    (hg' : ∀ t,|g t|≤C) (hb : ∀ t,|B t|≤C*|t|) (hd : ∀ t,HasDerivAt B (g t) t) :
    (∫ t,cauchy t*g t)= -(∫ t,rate t*B t) := by
  have h : Continuous B := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hi : Integrable (cauchy*g) :=
    (cauchy_int.mul_const C).mono' (cauchy_cont.mul hg).aestronglyMeasurable
      (.of_forall fun t => cauchy_mul (hg' t) t)
  have ha : Tendsto (fun t : ℝ => |t|) atTop atTop :=
    tendsto_id.congr' ((eventually_ge_atTop 0).mono fun _ ht => (abs_of_nonneg ht).symm)
  have hz : Tendsto (fun t : ℝ => |t|) atBot atTop :=
    tendsto_neg_atBot_atTop.congr' ((eventually_le_atBot 0).mono fun _ ht => (abs_of_nonpos ht).symm)
  have he := integral_mul_deriv_eq_deriv_mul rate_deriv hd hi (rate_int hc h hb)
    (kernel_end hz hc hb) (kernel_end ha hc hb)
  simpa only [sub_zero,zero_sub] using he

end UV.ParityFinish

end

/-! An exact real-variable expression for the Poisson integral of
each slice. It depends continuously on a pointwise limit of the
primitives under the single common Lipschitz bound. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped NNReal
def increment (A : ℝ → ℝ) (x y t : ℝ) := (A (x+y*t)-A x)/y

theorem increment_cont {A : ℝ → ℝ} (ha : Continuous A) (x y : ℝ) :
    Continuous (increment A x y) := by unfold increment;fun_prop

variable {C : ℝ≥0} {A : ℝ → ℝ} {y : ℝ}

theorem increment_bound (ha : LipschitzWith C A) (x : ℝ) (hy : 0<y) (t : ℝ) :
    |increment A x y t| ≤ (C:ℝ)*|t| := by
  have h := ha.dist_le_mul (x+y*t) x
  rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos hy] at h
  rw [increment,abs_div,abs_of_pos hy]
  exact (div_le_iff₀ hy).mpr (h.trans_eq (by ring))

theorem increment_deriv {g : ℝ → ℝ} (h : Continuous g) (x : ℝ) (hy : 0<y) (t : ℝ) :
    HasDerivAt (increment (primitive g) x y) (g (x+y*t)) t := by
  have hf : HasDerivAt (fun u => x+y*u) y t := by
    simpa using ((hasDerivAt_id' t).const_mul y).const_add x
  have he := (((primitive_deriv h (x+y*t)).comp t hf).sub_const (primitive g x)).div_const y
  rw [mul_div_cancel_right₀ _ hy.ne'] at he
  exact he

theorem slice_kernel {g : ℝ → ℝ} (h : Continuous g) (hb : ∀ t,|g t|≤(C:ℝ))
    (x : ℝ) (hy : 0<y) :
    (∫ t,cauchy t * g (x+y*t))= -(∫ t,rate t*increment (primitive g) x y t) :=
  primitive_kernel C.coe_nonneg (h.comp (continuous_const.add (continuous_const.mul continuous_id)))
    (fun _ => hb _) (increment_bound (primitive_lip h hb) x hy) (increment_deriv h x hy)

theorem kernel_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {G : ι → ℝ → ℝ} {g : ℝ → ℝ} (hb : ∀ᶠ j in l,∀ t,|G j t|≤(C:ℝ)*|t|)
    (hc : ∀ᶠ j in l,Continuous (G j)) (hl : ∀ t,Tendsto (fun j => G j t) l (𝓝 (g t))) :
    Tendsto (fun j => ∫ t,rate t*G j t) l (𝓝 (∫ t,rate t*g t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => cauchy t*(2*C))
    ?_ ?_ (cauchy_int.mul_const _) ?_
  · exact hc.mono fun _ h => (rate_cont.mul h).aestronglyMeasurable
  · exact hb.mono fun _ h => .of_forall fun t => rate_bound C.coe_nonneg (h t)
  exact .of_forall fun t => tendsto_const_nhds.mul (hl t)

variable {F : ℂ → ℂ}

theorem primitive_average (hf : UpperAnalytic F) (hb : InStrip F C)
    {φ : ℕ → ℕ} (hp : StrictMono φ)
    (ha : ∀ x,Tendsto (fun j => primitive (fun v => AtHeight F v (height (φ j))) x)
      atTop (𝓝 (A x))) (x : ℝ) (hy : 0<y) :
    (∫ t,rate t * increment A x y t)= -(Real.pi * AtHeight F x y) := by
  let a := fun j => height (φ j)
  let P := fun j => primitive (fun v => AtHeight F v (a j))
  have hc (j) : Continuous (fun v => AtHeight F v (a j)) := horizontal_cont hf (height_pos _)
  have hd (j) := horizontal_bound hb (height_pos (φ j))
  have hz (j) : LipschitzWith C (P j) := primitive_lip (hc j) (hd j)
  have h1 : Tendsto (fun j => ∫ t,rate t*increment (P j) x y t) atTop
      (𝓝 (∫ t,rate t*increment A x y t)) :=
    kernel_limit (C:=C) (.of_forall fun j => increment_bound (hz j) x hy)
      (.of_forall fun j => increment_cont (hz j).continuous x y)
      (fun t => ((ha (x+y*t)).sub (ha x)).div_const y)
  have ha' : Tendsto a atTop (𝓝 0) := (height_zero.mono_right nhdsWithin_le_nhds).comp hp.tendsto_atTop
  have ht : Tendsto (fun j => AtHeight F x (y+a j)) atTop (𝓝 (AtHeight F x y)) := by
    have he : ContinuousAt (AtHeight F x) y := by
      apply Complex.continuous_im.continuousAt.comp
      apply (hf ((x:ℂ)+(y:ℂ)*I) (by simpa using hy)).continuousAt.comp (f:=fun v : ℝ => (x:ℂ)+v*I)
      fun_prop
    have ht' : Tendsto (fun j => y+a j) atTop (𝓝 y) := by simpa using ha'.const_add y
    exact he.tendsto.comp ht'
  refine tendsto_nhds_unique h1 ((ht.const_mul Real.pi).neg.congr' ?_)
  filter_upwards with j
  have h := line_poisson hf hb x hy (height_pos (φ j))
  rw [slice_kernel (hc j) (hd j) x hy] at h
  exact (neg_eq_iff_eq_neg.mpr h.symm)

end UV.ParityFinish

end

/-! A vertical boundary theorem for the imaginary part of every
analytic symbol in a horizontal strip. The result is a true limit
almost everywhere, with its exact Poisson extension in the interior. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped NNReal
variable {C : ℝ≥0} {A : ℝ → ℝ} {x : ℝ}

theorem zoom {b : ℝ} (hb : HasDerivAt A b x) (t : ℝ) :
    Tendsto (fun y => increment A x y t) (𝓝[>] (0:ℝ)) (𝓝 (b*t)) := by
  have he : HasDerivAt (fun y => x+y*t) t 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const t).const_add x
  have hh : HasDerivAt (fun y => A (x+y*t)) (b*t) 0 := by
    have hd : HasDerivAt A b (x+(0:ℝ)*t) := by simpa using hb
    exact hd.comp 0 he
  simpa only [increment,zero_add,zero_mul,add_zero,smul_eq_mul,div_eq_mul_inv,
    mul_comm ( _ : ℝ)⁻¹] using hh.tendsto_slope_zero_right

theorem tangent_kernel (b : ℝ) :
    (∫ t,rate t*(b*t))= -(Real.pi*b) := by
  have h := primitive_kernel (g:=fun _ => b) (B:=fun t => b*t) (abs_nonneg b)
    continuous_const (fun _ => le_rfl) (fun t => (abs_mul _ _).le)
    (fun t => by simpa using (hasDerivAt_id' t).const_mul b)
  rw [integral_mul_const,cauchy_mass] at h
  exact neg_eq_iff_eq_neg.mp h.symm

variable {F : ℂ → ℂ} (hf : UpperAnalytic F) (hb : InStrip F C)
theorem vertical (ha : LipschitzWith C A)
    (hm : ∀ x : ℝ,∀ y>0,(∫ t,rate t * increment A x y t)= -(Real.pi*AtHeight F x y))
    (hd : DifferentiableAt ℝ A x) :
    Tendsto (AtHeight F x) (𝓝[>] 0) (𝓝 (deriv A x)) := by
  have hl : Tendsto (fun y => ∫ t,rate t*increment A x y t) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t,rate t*(deriv A x*t))) := by
    refine kernel_limit (C:=C) ?_ (.of_forall fun y => increment_cont ha.continuous x y)
      (zoom hd.hasDerivAt)
    exact (eventually_mem_nhdsWithin).mono (fun y hy => increment_bound ha x hy)
  rw [tangent_kernel] at hl
  have he := hl.neg.div_const Real.pi
  rw [neg_neg,mul_div_cancel_left₀ _ Real.pi_pos.ne'] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [hm x y hy,neg_neg,mul_div_cancel_left₀ _ Real.pi_pos.ne']

include hf hb in
theorem boundary :
    ∃ A : ℝ → ℝ,LipschitzWith C A ∧
      ∀ᵐ x : ℝ,Tendsto (AtHeight F x) (𝓝[>] 0) (𝓝 (deriv A x)) := by
  obtain ⟨φ,A,hp,hA,ha⟩ := horizontal_subseq hf hb
  refine ⟨A,hA,?_⟩
  filter_upwards [hA.ae_differentiableAt (μ:=volume)] with x hx
  exact vertical hA (fun x _ hy => primitive_average hf hb hp ha x hy) hx

end UV.ParityFinish

end

/-! Pass from positive slices to the actual boundary representative.
The affine variable substitution transports its exceptional set to
a null set for every fixed interior point. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open MeasureTheory.Measure
variable {F : ℂ → ℂ} {C : ℝ} (hf : UpperAnalytic F) (hb : InStrip F C)

theorem affine_ae {P : ℝ → Prop} (h : ∀ᵐ t,P t) (x : ℝ) {y : ℝ} (hy : y≠0) :
    ∀ᵐ t,P (x+y*t) :=
  (quasiMeasurePreserving_smul volume hy).ae
    ((measurePreserving_add_left volume x).quasiMeasurePreserving.ae h)

include hf in
theorem height_cont (x : ℝ) {y : ℝ} (hy : 0<y) : ContinuousAt (AtHeight F x) y := by
  apply Complex.continuous_im.continuousAt.comp
  apply (hf ((x:ℂ)+(y:ℂ)*I) (by simpa using hy)).continuousAt.comp (f:=fun v : ℝ => (x:ℂ)+v*I)
  fun_prop

include hf hb in
theorem poisson {b : ℝ → ℝ}
    (h : ∀ᵐ t,Tendsto (AtHeight F t) (𝓝[>] 0) (𝓝 (b t))) (x : ℝ) {y : ℝ} (hy : 0<y) :
    (∫ t,cauchy t*b (x+y*t))=Real.pi*AtHeight F x y := by
  let M := fun a t => cauchy t*AtHeight F (x+y*t) a
  have ht : Tendsto (fun a => ∫ t,M a t) (𝓝[>] 0) (𝓝 (∫ t,cauchy t*b (x+y*t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => cauchy t*C)
      ?_ ?_ (cauchy_int.mul_const C) ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact (cauchy_cont.mul ((horizontal_cont hf ha).comp
        (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact .of_forall fun t => cauchy_mul (horizontal_bound hb ha _) t
    exact (affine_ae h x hy.ne').mono fun _ hl => tendsto_const_nhds.mul hl
  have hh : Tendsto (fun a => y+a) (𝓝[>] (0:ℝ)) (𝓝 y) := by
    have h0 : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h0.const_add y
  refine tendsto_nhds_unique ht ((((height_cont hf x hy).tendsto.comp hh).const_mul
    Real.pi).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (line_poisson hf hb x hy ha).symm

end UV.ParityFinish

end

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

end

/-! Uniform resolvent domination for nonnegative spectral parameters.
Constants are local in the external complex variable and do not
depend on the upper integration endpoint. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def Guard (z : ℂ) (D : ℝ) := 0<D ∧ ∀ v : ℝ,0<v → 1+v≤D*‖z+v‖
variable {z w : ℂ} {D E : ℝ}

theorem make_guard {c : ℝ} (hc : 0<c) (h : ∀ v : ℝ,0<v → c≤‖z+v‖) :
    ∃ D,Guard z D := by
  refine ⟨(1+‖z‖)/c+1,by positivity,?_⟩
  intro v hv
  have hm : v≤‖z+v‖+‖z‖ := by
    simpa only [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv] using
      norm_sub_le (z+(v:ℂ)) z
  have ht := mul_le_mul_of_nonneg_left (h v hv) (show 0≤(1+‖z‖)/c by positivity)
  rw [div_mul_cancel₀ _ hc.ne'] at ht
  linarith

theorem guard_upper (hz : 0<z.im) : ∃ D,Guard z D := by
  apply make_guard hz
  intro v _
  simpa using (Complex.im_le_norm (z+(v:ℂ)))

theorem guard_real {x : ℝ} (hx : 0<x) : ∃ D,Guard x D := by
  apply make_guard hx
  intro v hv
  exact (show x≤((x:ℂ)+(v:ℂ)).re by simp [hv.le]).trans (Complex.re_le_norm _)

theorem Guard.nonzero (h : Guard z D) {v : ℝ} (hv : 0<v) : z+v≠0 := by
  intro he
  have ht := h.2 v hv
  rw [he,norm_zero,mul_zero] at ht
  linarith

theorem Guard.near (h : Guard z D) : ∀ᶠ w in 𝓝 z,Guard w (2*D) := by
  have hd := h.1
  have hc : ContinuousAt (fun w => D*‖z-w‖) z := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds (by simp : D*‖z-z‖<1/2))] with w hw
  refine ⟨by positivity,fun v hv => ?_⟩
  have hs : ‖z+v‖≤‖z-w‖+‖w+v‖ := by
    simpa only [←add_assoc,sub_add_cancel] using norm_add_le (z-w) (w+(v:ℂ))
  linarith [mul_le_mul_of_nonneg_left hs hd.le,h.2 v hv]

theorem pair_guard (hz : Guard z D) (hw : Guard w E) {v : ℝ} (hv : 0<v) :
    ‖(z+v)⁻¹*(w+v)⁻¹‖ ≤ cauchy v*(D*E) := by
  rw [norm_mul,norm_inv,norm_inv,cauchy]
  have hd := hz.1
  have he := hw.1
  have hh : 1+v^2≤(D*‖z+v‖)*(E*‖w+v‖) :=
    (show 1+v^2≤(1+v)*(1+v) by nlinarith).trans
      (mul_le_mul (hz.2 _ hv) (hw.2 _ hv) (by positivity) (by positivity))
  have ht := norm_pos_iff.mpr (hz.nonzero hv)
  have hu := norm_pos_iff.mpr (hw.nonzero hv)
  field_simp
  linarith

def pair (b : ℝ → ℝ) (z w : ℂ) (v : ℝ) :=
  (b v:ℂ)*((z+v)⁻¹*(w+v)⁻¹)
def resolvent (b : ℝ → ℝ) (z w : ℂ) (v : ℝ) :=
  (b v:ℂ)*((z+v)⁻¹-(w+v)⁻¹)

theorem resolvent_pair (b : ℝ → ℝ) (hz : Guard z D) (hw : Guard w E) {v : ℝ} (hv : 0<v) :
    resolvent b z w v=(w-z)*pair b z w v := by
  have h := hz.nonzero hv
  have k := hw.nonzero hv
  unfold resolvent pair
  field_simp
  ring

variable {b : ℝ → ℝ} {M : ℝ} (hb : Measurable b) (hM : ∀ v,|b v|≤M)

include hM in
theorem pair_bound (hz : Guard z D) (hw : Guard w E) {v : ℝ} (hv : 0<v) :
    ‖pair b z w v‖≤cauchy v*(M*(D*E)) := by
  rw [pair,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (hM v) (pair_guard hz hw hv) (norm_nonneg _)
    ((abs_nonneg _).trans (hM v))).trans_eq (by ring)

include hb hM

theorem pair_int (hz : Guard z D) (hw : Guard w E) :
    IntegrableOn (pair b z w) (Ioi 0) := by
  apply (cauchy_int.mul_const (M*(D*E))).integrableOn.mono'
  · exact (show Measurable (pair b z w) by unfold pair;fun_prop).aestronglyMeasurable
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hv => pair_bound hM hz hw hv

theorem resolvent_int (hz : Guard z D) (hw : Guard w E) :
    IntegrableOn (resolvent b z w) (Ioi 0) :=
  ((pair_int hb hM hz hw).const_mul (w-z)).congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv => (resolvent_pair b hz hw hv).symm)

end UV.ParityFinish

end

/-! A once-anchored Cauchy transform of the signed phase.
Its complex derivative follows from the exact difference quotient
and an integrable majorant uniform in a neighborhood. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def transform (b : ℝ → ℝ) (x z : ℂ) := ∫ v in Ioi (0:ℝ),resolvent b z x v
def coupled (b : ℝ → ℝ) (z w : ℂ) := ∫ v in Ioi (0:ℝ),pair b z w v

variable {b : ℝ → ℝ} {M D E J : ℝ} {z w x : ℂ}
  (hb : Measurable b) (hM : ∀ v,|b v|≤M)

theorem transform_pair (b : ℝ → ℝ) (hz : Guard z D) (hw : Guard w E) :
    transform b w z=(w-z)*coupled b z w := by
  rw [transform,coupled,←integral_const_mul]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun _ hv => resolvent_pair b hz hw hv)

include hb hM

theorem coupled_cont (hz : Guard z D) (hw : Guard w E) :
    ContinuousAt (fun u => coupled b u w) z := by
  refine tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (F:=fun u => pair b u w) (f:=pair b z w)
    (fun v => cauchy v*(M*((2*D)*E))) ?_ ?_ (cauchy_int.mul_const _).integrableOn ?_
  · exact hz.near.mono fun _ h => (pair_int hb hM h hw).aestronglyMeasurable
  · exact hz.near.mono fun _ h => (ae_restrict_mem measurableSet_Ioi).mono
      fun _ hv => pair_bound hM h hw hv
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact (show ContinuousAt (fun u => pair b u w v) z by
    have h := hz.nonzero hv
    unfold pair
    fun_prop (disch:=assumption))

theorem transform_inc (hx : Guard x J) (hz : Guard z D) (hw : Guard w E) :
    transform b x w-transform b x z=(z-w)*coupled b w z := by
  rw [←transform_pair b hw hz,transform,transform,transform,
    ←integral_sub (resolvent_int hb hM hw hx) (resolvent_int hb hM hz hx)]
  exact integral_congr_ae (.of_forall fun v => by simp only [resolvent];ring)

theorem transform_deriv (hx : Guard x J) (hz : Guard z D) :
    HasDerivAt (transform b x) (-coupled b z z) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hh := (coupled_cont hb hM hz hz).neg.tendsto.mono_left (nhdsWithin_le_nhds (s:={z}ᶜ))
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hz.near.filter_mono nhdsWithin_le_nhds] with w hw h
  rw [slope_def_field,transform_inc hb hM hx hz h]
  have hne : w-z≠0 := sub_ne_zero.mpr hw
  field_simp
  ring

end UV.ParityFinish

end

/-! The Poisson integral of the actual boundary density is the
imaginary part of the anchored Cauchy transform. The factor two
is from pairing the two Dirac parities before taking the phase. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open MeasureTheory.Measure

theorem reverse_scale (f : ℝ → ℝ) (x : ℝ) {y : ℝ} (hy : 0<y) :
    (∫ t,(-y)*f (-(x+y*t)))= -(∫ v,f v) := by
  have he (t : ℝ) : -(x+y*t)= -x+(-y)*t := by ring
  simp_rw [he]
  rw [integral_const_mul,integral_comp_mul_left (fun v => f (-x+v)),
    integral_add_left_eq_self,abs_inv,abs_neg,abs_of_pos hy,smul_eq_mul]
  field_simp

theorem phase_kernel (b : ℝ → ℝ) {y : ℝ} (hy : 0<y) (x a t : ℝ) :
    (-y)*(resolvent b ((x:ℂ)+(y:ℂ)*I) a (-(x+y*t))).im=
      cauchy t*b (-(x+y*t)) := by
  simp only [resolvent,mul_im,ofReal_im,mul_re,ofReal_re,add_im,sub_im,I_im,I_re,
    add_re,Complex.inv_im,Complex.normSq_apply,zero_mul,zero_div,add_zero,sub_zero,
    zero_add,mul_one,neg_zero,cauchy]
  have he : 0<(x+ -(x+y*t))^2+y^2 := by positivity
  field_simp
  ring

variable {n : ℕ} (G : Covariance n)

theorem phase_full (z : ℂ) (a : ℝ) :
    (∫ v in Ioi (0:ℝ),(resolvent G.phase z a v).im)=∫ v,(resolvent G.phase z a v).im := by
  rw [←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ v : ℝ,v≠0 by simp [ae_iff]] with v hv
  rcases lt_or_gt_of_ne hv with h|h
  · rw [indicator_of_notMem (show v∉Ioi (0:ℝ) from not_lt.mpr h.le)]
    simp [resolvent,phase_negative G h]
  exact indicator_of_mem h _

theorem physical_im (ha : Holomorphic G) {a : ℝ} (ha' : 0<a) {z : ℂ} (hz : 0<z.im) :
    (transform G.phase a z).im=2*(paritySymbol G z).im := by
  obtain ⟨_,hc⟩ := guard_upper hz
  obtain ⟨_,hd⟩ := guard_real ha'
  have hi := resolvent_int G.measurable G.bound hc hd
  have h := reverse_scale (fun v => (resolvent G.phase z a v).im) z.re hz
  have hs : (z.re:ℂ)+(z.im:ℂ)*I=z := by simp
  have hk (t : ℝ) : -z.im*(resolvent G.phase z a (-(z.re+z.im*t))).im=
      cauchy t*G.phase (-(z.re+z.im*t)) := by
    simpa only [hs] using phase_kernel G.phase hz z.re a t
  simp_rw [hk] at h
  rw [phase_poisson G ha _ hz,hs] at h
  change Complex.imCLM (∫ v in Ioi (0:ℝ),resolvent G.phase z a v)=_
  rw [←Complex.imCLM.integral_comp_comm hi]
  simp only [Complex.imCLM_apply]
  rw [phase_full]
  linarith

end UV.ParityFinish

end

/-! An analytic function with a real image on the upper half-plane
is constant there. Continuity fixes this constant at any strictly
positive reference point. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

theorem vertical_approach (z : ℂ) :
    Tendsto (fun t : ℝ => z+t*I) (𝓝[>] 0) (𝓝 z) := by
  have h : ContinuousAt (fun t : ℝ => z+t*I) 0 := by fun_prop
  simpa using (h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))

theorem upper_rigid {F : ℂ → ℂ} (hf : UpperAnalytic F) (hr : ∀ z : ℂ,0<z.im → (F z).im=0) :
    ∃ c : ℂ,∀ z : ℂ,0<z.im → F z=c := by
  let U := {z : ℂ | 0<z.im}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hconv : Convex ℝ U := convex_halfSpace_gt Complex.imLm.isLinear 0
  have hd : DifferentiableOn ℂ F U := fun z hz => (hf z hz).differentiableWithinAt
  rcases (hd.analyticOnNhd hopen).is_constant_or_isOpen hconv.isPreconnected with h|h
  · exact h
  have hi : I∈U := by simp [U]
  have ht := (vertical_approach (F I)).eventually
    ((h U (Subset.refl _) hopen).mem_nhds (mem_image_of_mem F hi))
  obtain ⟨t,⟨z,hz,he⟩,ht'⟩ := (ht.and self_mem_nhdsWithin).exists
  have h0 := hr z hz
  rw [he] at h0
  simp [hr I hi] at h0
  exact False.elim ((ne_of_gt (show 0<t from ht')) h0)

theorem vertical_value {F : ℂ → ℂ} {x : ℝ} {c : ℂ}
    (hf : ContinuousAt F (x:ℂ)) (hc : ∀ z : ℂ,0<z.im → F z=c) : F x=c := by
  refine tendsto_nhds_unique (hf.tendsto.comp (vertical_approach x))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hc ((x:ℂ)+t*I) (by simpa using (show 0<t from ht))).symm

end UV.ParityFinish

end

/-! Subtracted spectral identity for the actual trace logarithm.
Only differences are used. The proof assigns no finite value to the
unsubtracted vacuum integral. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {n : ℕ} (G : Covariance n) {a : ℝ} (ha : 0<a) (hg : Holomorphic G)

def remainder (a : ℝ) (z : ℂ) := paritySymbol G z-transform G.phase a z/2

include ha in
theorem remainder_cont {x : ℝ} (hx : 0<x) : ContinuousAt (remainder G a) (x:ℂ) := by
  obtain ⟨_,hc⟩ := guard_real ha
  obtain ⟨_,hd⟩ := guard_real hx
  exact (axis_cont G hx).sub
    ((transform_deriv G.measurable G.bound hc hd).continuousAt.div_const 2)

include ha hg

theorem symbol_constant : ∀ z : ℂ,0<z.im → remainder G a z=paritySymbol G a := by
  obtain ⟨_,hc⟩ := guard_real ha
  have hf : UpperAnalytic (remainder G a) := by
    intro z hz
    obtain ⟨_,hd⟩ := guard_upper hz
    exact (symbol_diff G hg hz).sub
      ((transform_deriv G.measurable G.bound hc hd).differentiableAt.div_const 2)
  have hr (z : ℂ) (hz : 0<z.im) : (remainder G a z).im=0 := by
    rw [remainder,sub_im,Complex.div_ofNat_im,physical_im G hg ha hz]
    ring
  obtain ⟨c,hc'⟩ := upper_rigid hf hr
  have he := vertical_value (remainder_cont G ha ha) hc'
  simp [remainder,transform,resolvent] at he
  exact fun z hz => (hc' z hz).trans he.symm

theorem dispersion_upper {z : ℂ} (hz : 0<z.im) :
    paritySymbol G z-paritySymbol G a=transform G.phase a z/2 := by
  have h := symbol_constant G ha hg z hz
  unfold remainder at h
  linear_combination h

theorem dispersion_axis {x : ℝ} (hx : 0<x) :
    paritySymbol G x-paritySymbol G a=transform G.phase a x/2 := by
  have h := vertical_value (remainder_cont G ha hx) (symbol_constant G ha hg)
  unfold remainder at h
  linear_combination h

end UV.ParityFinish

end

/-! A dilation by a strictly interior Feynman fraction. Its Jacobian
cancels the scale in the resolvent. The transverse Hessian retains
one copy of h. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

theorem dilate_transform (b : ℝ → ℝ) (x z : ℂ) {h : ℝ} (hh : 0<h) :
    transform b (h*x) (h*z)=transform (fun v => b (h*v)) x z := by
  have he : (h:ℂ)≠0 := by exact_mod_cast hh.ne'
  have hchange := integral_comp_mul_left_Ioi (resolvent b (h*z) (h*x)) 0 hh
  rw [mul_zero,Complex.real_smul,Complex.ofReal_inv] at hchange
  unfold transform
  rw [←mul_inv_cancel_left₀ he (∫ v in Ioi (0:ℝ),resolvent b (h*z) (h*x) v),
    ←hchange,←integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [resolvent,Complex.ofReal_mul,←mul_add,mul_inv]
  field_simp

def layer (b : ℝ → ℝ) (u v : ℝ) := parityFeynman u*b (parityFeynman u*v)
def panel (b : ℝ → ℝ) (a z : ℂ) (u : ℝ) := transform (layer b u) a z

theorem panel_scale (b : ℝ → ℝ) (a z : ℂ) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    panel b a z u=parityFeynman u*
      transform b (parityFeynman u*a) (parityFeynman u*z) := by
  rw [dilate_transform b a z (parity_feynman_bounds hu).1,panel,transform,transform,
    ←integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun v => by simp [resolvent,layer,mul_assoc]

variable {b : ℝ → ℝ} {M D E : ℝ} {a z : ℂ}

theorem layer_bound (hb : ∀ v,|b v|≤M) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) (v : ℝ) :
    |layer b u v|≤M := by
  obtain ⟨hh,h1⟩ := parity_feynman_bounds hu
  rw [layer,abs_mul,abs_of_pos hh]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hb _)

theorem layer_measurable (hb : Measurable b) (u : ℝ) : Measurable (layer b u) := by
  unfold layer; fun_prop

theorem panel_bound (hb : ∀ v,|b v|≤M) (ha : Guard a D) (hz : Guard z E)
    {u v : ℝ} (hu : u∈Ioo (0:ℝ) 1) (hv : v∈Ioi (0:ℝ)) :
    ‖resolvent (layer b u) z a v‖≤cauchy v*(M*(E*D)*‖a-z‖) := by
  rw [resolvent_pair _ hz ha hv,norm_mul]
  exact (mul_le_mul_of_nonneg_left (pair_bound (layer_bound hb hu) hz ha hv)
    (norm_nonneg _)).trans_eq (by ring)

end UV.ParityFinish

end

/-! Absolute Fubini for the subtracted transverse density and
holomorphy of its continuation with the same reference. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open MeasureTheory.Measure
variable {b : ℝ → ℝ} {M D E : ℝ} {a z : ℂ}
  (hb : Measurable b) (hm : ∀ v,|b v|≤M)
include hb hm

theorem panel_joint (ha : Guard a D) (hz : Guard z E) :
    Integrable (fun p : ℝ×ℝ => resolvent (layer b p.1) z a p.2)
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioi 0))) := by
  have hd := (integrable_const (1:ℝ) (μ:=volume.restrict (Ioo (0:ℝ) 1))).mul_prod
    ((cauchy_int.mul_const (M*(E*D)*‖a-z‖)).integrableOn (s:=Ioi (0:ℝ)))
  apply hd.mono'
  · apply Measurable.aestronglyMeasurable
    unfold resolvent layer parityFeynman
    fun_prop
  have h : ∀ᵐ p ∂(volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ))),
      p∈Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ) := by
    rw [ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Ioi)]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with _ hu
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with _ hv using ⟨hu,hv⟩
  filter_upwards [h] with p hp
  simp only [one_mul]
  exact panel_bound hm ha hz hp.1 hp.2

theorem panel_int (ha : Guard a D) (hz : Guard z E) :
    IntegrableOn (panel b a z) (Ioo 0 1) := (panel_joint hb hm ha hz).integral_prod_left

theorem panel_identity (ha : Guard a D) (hz : Guard z E) :
    transform (parityPhaseCut b) a z=∫ u in Ioo 0 1,panel b a z u := by
  simp only [panel,transform]
  rw [integral_integral_swap (panel_joint hb hm ha hz)]
  apply integral_congr_ae
  exact .of_forall fun v => by
    simp only [resolvent,parityPhaseCut,layer,integral_mul_const,integral_complex_ofReal]

def continuation (b : ℝ → ℝ) (a z : ℂ) := transform (parityPhaseCut b) a z

theorem continuation_diff (ha : Guard a D) (hz : Guard z E) :
    DifferentiableAt ℂ (continuation b a) z :=
  (transform_deriv (parity_phase_cut_measurable hb) (parity_phase_cut_bound hm)
    ha hz).differentiableAt

end UV.ParityFinish

end

/-! Null sets in the spectral variable remain null for almost
every shell and almost every fraction. The exceptional set of
the vertical limit need not be Borel. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open MeasureTheory.Measure
theorem fraction_transfer {P : ℝ → Prop} (h : ∀ᵐ x,P x) :
    ∀ᵐ S ∂volume.restrict (Ioi (0:ℝ)),∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1),
      P (parityFeynman u*S) := by
  obtain ⟨T,hs,hm,ht⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hb : ∀ᵐ x : ℝ,x∉T := by simpa [ae_iff] using ht
  have hj : MeasurableSet {p : ℝ×ℝ | parityFeynman p.2*p.1∉T} :=
    hm.compl.preimage (show Measurable (fun p : ℝ×ℝ => parityFeynman p.2*p.1) by
      unfold parityFeynman; fun_prop)
  have hh : ∀ᵐ S : ℝ,∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1), parityFeynman u*S∉T := by
    rw [Measure.ae_ae_comm (p:=fun S u => parityFeynman u*S∉T) hj]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (quasiMeasurePreserving_smul volume (parity_feynman_bounds hu).1.ne').ae hb
  filter_upwards [ae_restrict_of_ae hh] with S hS
  filter_upwards [hS] with u hu
  exact of_not_not (fun hP => hu (hs hP))

theorem inward {h : ℝ} (hh : 0<h) :
    Tendsto (fun y : ℝ => h*y) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using ((show ContinuousAt (fun y : ℝ => h*y) 0 by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact mul_pos hh hy

variable {n : ℕ} (G : Covariance n) (hg : Holomorphic G) {a y : ℝ}
include hg

theorem rim_identity (ha : 0<a) (hy : 0<y) (S : ℝ) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    (panel G.phase a (rim (-S) y) u).im=
      -Real.pi*(parityFeynman u*G.interior (parityFeynman u*S) (parityFeynman u*y)) := by
  have hh := (parity_feynman_bounds hu).1
  have he : (parityFeynman u:ℂ)*rim (-S) y=rim (-(parityFeynman u*S)) (parityFeynman u*y) :=
    by simp [rim];ring
  have hz : 0<(rim (-(parityFeynman u*S)) (parityFeynman u*y)).im :=
    by simpa [rim] using mul_pos hh hy
  rw [panel_scale G.phase _ _ hu,he,←Complex.ofReal_mul,mul_im,ofReal_im,zero_mul,add_zero,
    ofReal_re,physical_im G hg (mul_pos hh ha) hz]
  simp only [paritySymbol,rim,add_re,add_im,ofReal_re,ofReal_im,mul_im,mul_re,I_im,I_re,
    mul_zero,add_zero,sub_zero,mul_one,zero_add,neg_neg,Covariance.interior]
  field_simp

end UV.ParityFinish

end

/-! The absorptive part is derived from the analytic upper rim. The
reference term is real and the readout has yet to be applied. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {n : ℕ} (G : Covariance n) (hg : Holomorphic G) {a y : ℝ}
include hg

theorem rim_average (ha : 0<a) (hy : 0<y) (S : ℝ) :
    (continuation G.phase a (rim (-S) y)).im= -Real.pi*
      ∫ u in Ioo 0 1,parityFeynman u*G.interior (parityFeynman u*S) (parityFeynman u*y) := by
  obtain ⟨_,hc⟩ := guard_real ha
  obtain ⟨_,hd⟩ := guard_upper (show 0<(rim (-S) y).im by simpa [rim] using hy)
  have hi := panel_int G.measurable G.bound hc hd
  rw [continuation,panel_identity G.measurable G.bound hc hd,←integral_const_mul]
  rw [←Complex.imCLM_apply,←Complex.imCLM.integral_comp_comm hi]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ hu => rim_identity G hg ha hy S hu)

theorem physical_jump (ha : 0<a) :
    ∀ᵐ S ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun y => (continuation G.phase a (rim (-S) y)).im) (𝓝[>] 0)
        (𝓝 (-Real.pi*parityPhaseCut G.phase S)) := by
  filter_upwards [fraction_transfer (phase_ae G hg)] with S hS
  let F := fun y u => parityFeynman u*G.interior (parityFeynman u*S) (parityFeynman u*y)
  have ht : Tendsto (fun y => ∫ u in Ioo 0 1,F y u) (𝓝[>] 0)
      (𝓝 (parityPhaseCut G.phase S)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (n:ℝ))
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨_,hc⟩ := guard_real ha
      obtain ⟨_,hd⟩ := guard_upper (show 0<(rim (-S) y).im by
        simpa [rim] using (show 0<y from hy))
      have hm := (panel_int G.measurable G.bound hc hd).aestronglyMeasurable
      apply ((Complex.continuous_im.comp_aestronglyMeasurable hm).const_mul
        (-Real.pi)⁻¹).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      simp only [rim_identity G hg ha hy S hu,F]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      obtain ⟨hh,h1⟩ := parity_feynman_bounds hu
      rw [Real.norm_eq_abs]
      simp only [F,abs_mul,abs_of_pos hh]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (G.interior_bound _ (mul_pos hh hy))
    filter_upwards [hS,ae_restrict_mem measurableSet_Ioo] with u hu hh
    exact tendsto_const_nhds.mul (hu.comp (inward (parity_feynman_bounds hh).1))
  refine (tendsto_const_nhds.mul ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (rim_average G hg ha hy S).symm

end UV.ParityFinish

end

/-! Absolute change of order for the signed phase and the difference
of two heat functions. The large-spectral-parameter cancellation
takes place before integration. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def ray (x v t : ℝ) := Real.exp (-(v+x)*t)
def melted (b : ℝ → ℝ) (x a : ℝ) (p : ℝ×ℝ) :=
  b p.2*(ray x p.2 p.1-ray a p.2 p.1)

variable {x a v : ℝ} (hx : 0<x) (ha : 0<a) (hv : 0<v)

include hv hx in
theorem ray_int : IntegrableOn (ray x v) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (add_pos hv hx)) 0

include hv hx in
theorem ray_value : (∫ t in Ioi 0,ray x v t)=(x+v)⁻¹ := by
  unfold ray
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos hv hx))]
  rw [mul_zero,Real.exp_zero,neg_div_neg_eq,add_comm v x,one_div]

include hv hx ha

theorem ray_aux (h : x≤a) :
    (∫ t in Ioi 0,|ray x v t-ray a v t|)=|(x+v)⁻¹-(a+v)⁻¹| := by
  have he : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      |ray x v t-ray a v t|=ray x v t-ray a v t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (show v+x≤v+a by linarith)) (le_of_lt ht))))
  rw [integral_congr_ae he,integral_sub (ray_int hx hv) (ray_int ha hv),
    ray_value hx hv,ray_value ha hv]
  have hp : (a+v)⁻¹≤(x+v)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (add_pos hx hv) (show x+v≤a+v by linarith)
  exact (abs_of_nonneg (sub_nonneg.mpr hp)).symm

theorem ray_abs :
    (∫ t in Ioi 0,|ray x v t-ray a v t|)=|(x+v)⁻¹-(a+v)⁻¹| := by
  rcases le_total x a with h|h
  · exact ray_aux hx ha hv h
  simpa only [abs_sub_comm (ray a v _) (ray x v _),abs_sub_comm (a+v)⁻¹ (x+v)⁻¹] using
    ray_aux ha hx hv h

theorem melted_fibre (b : ℝ → ℝ) :
    ((∫ t in Ioi 0,melted b x a (t,v) : ℝ):ℂ)=resolvent b x a v := by
  simp only [melted,integral_const_mul,integral_sub (ray_int hx hv) (ray_int ha hv),
    ray_value hx hv,ray_value ha hv,resolvent]
  push_cast
  rfl

theorem melted_norm (b : ℝ → ℝ) :
    (∫ t in Ioi 0,‖melted b x a (t,v)‖)=‖resolvent b x a v‖ := by
  have he : resolvent b x a v= ((b v*((x+v)⁻¹-(a+v)⁻¹):ℝ):ℂ) := by simp [resolvent]
  simp only [melted,Real.norm_eq_abs,abs_mul,integral_const_mul,ray_abs hx ha hv,he,
    Complex.norm_real]

end UV.ParityFinish

end

/-! The same covariance supplies the heat weight. For strictly
positive eigenvalues the anchored heat representation is absolutely
convergent. No claim about the unanchored trace follows from it. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {x a : ℝ} {b : ℝ → ℝ} {M : ℝ} (hb : Measurable b) (hm : ∀ v,|b v|≤M)
  (hx : 0<x) (ha : 0<a)

include hb hm hx ha

theorem melted_int :
    Integrable (melted b x a) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have h : Measurable (melted b x a) := by unfold melted ray; fun_prop
  rw [integrable_prod_iff' h.aestronglyMeasurable]
  obtain ⟨_,hc⟩ := guard_real hx
  obtain ⟨_,hd⟩ := guard_real ha
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact ((ray_int hx hv).sub (ray_int ha hv)).const_mul (b v)
  exact (resolvent_int hb hm hc hd).norm.congr ((ae_restrict_mem measurableSet_Ioi).mono
    fun _ hv => (melted_norm hx ha hv b).symm)

def heatPair (b : ℝ → ℝ) (x a t : ℝ) :=
  (Real.exp (-t*x)-Real.exp (-t*a))*parityHeatPhase b t

omit hb hm hx ha in
theorem melted_time (b : ℝ → ℝ) (x a t : ℝ) :
    (∫ v in Ioi 0,melted b x a (t,v))=heatPair b x a t := by
  rw [heatPair,parityHeatPhase,←integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only [melted,ray]
  rw [show -(v+x)*t= -t*x+ -t*v by ring,show -(v+a)*t= -t*a+ -t*v by ring,
    Real.exp_add,Real.exp_add]
  ring

theorem heat_pair :
    IntegrableOn (heatPair b x a) (Ioi 0) ∧
    ((∫ t in Ioi 0,heatPair b x a t : ℝ):ℂ)=transform b a x := by
  have hi := melted_int hb hm hx ha
  have he : heatPair b x a=fun t => ∫ v in Ioi 0,melted b x a (t,v) :=
    (funext fun t => melted_time b x a t).symm
  rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap (f:=fun t v => melted b x a (t,v)) hi,←integral_complex_ofReal,transform]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv =>
    melted_fibre hx ha hv b)

omit hb hm in
theorem heat_symbol {n : ℕ} (G : Covariance n) (hg : Holomorphic G) :
    paritySymbol G x-paritySymbol G a=((∫ t in Ioi 0,heatPair G.phase x a t : ℝ):ℂ)/2 := by
  rw [dispersion_axis G ha hg hx,(heat_pair G.measurable G.bound hx ha).2]

end UV.ParityFinish

end

/-! Cancellation in the difference at two strictly positive
spacelike transfers is uniform down to small proper time. The
individual heat coefficients are still tested without a subtraction. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {b : ℝ → ℝ} {x a M : ℝ}
def contrast (b : ℝ → ℝ) (x a : ℝ) (p : ℝ×ℝ) :=
  heatIntegrand b x p.1 p.2-heatIntegrand b a p.1 p.2

theorem small_exp {s : ℝ} (hs : 0≤s) : |Real.exp (-s)-1|≤s := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)))]
  linarith [Real.add_one_le_exp (-s)]

theorem heat_gap {t h : ℝ} (ht : 0<t) (hh : 0<h) (hx : 0<x) (ha : 0<a) :
    |Real.exp (-t*(h*x))-Real.exp (-t*(h*a))|≤t*h*(x+a) := by
  simp only [neg_mul]
  have he := abs_sub_le (Real.exp (-(t*(h*x)))) 1 (Real.exp (-(t*(h*a))))
  rw [abs_sub_comm 1 _] at he
  exact he.trans ((add_le_add (small_exp (by positivity)) (small_exp (by positivity))).trans_eq
    (by ring))

variable (hb : Measurable b) (hm : ∀ v,|b v|≤M) (hx : 0<x) (ha : 0<a)
  {t u : ℝ} (ht : 0<t) (hu : u∈Ioo (0:ℝ) 1)

include hb hm hx ha ht hu

theorem contrast_small : ‖contrast b x a (t,u)‖≤M*(x+a) := by
  obtain ⟨hh,h1⟩ := parity_feynman_bounds hu
  have hp : 0≤M := (abs_nonneg _).trans (hm 0)
  simp only [contrast,heatIntegrand,←sub_mul,←mul_sub,norm_mul,Real.norm_of_nonneg hh.le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (show ‖Real.exp (-t*(parityFeynman u*x))-Real.exp (-t*(parityFeynman u*a))‖≤
      t*parityFeynman u*(x+a) by rw [Real.norm_eq_abs];exact heat_gap ht hh hx ha) hh.le)
    (heat_bound hb hm ht) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (parityFeynman u*parityFeynman u)*(M*(x+a)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (mul_le_one₀ h1 hh.le h1)

theorem contrast_tail : ‖contrast b x a (t,u)‖≤(M/x+M/a)/t^2 := by
  refine (norm_sub_le _ _).trans ((add_le_add (heat_tail hb hm hx ht hu)
    (heat_tail hb hm ha ht hu)).trans_eq ?_)
  rw [Real.rpow_neg ht.le,Real.rpow_two]
  ring

def uniformCost (M x a : ℝ) := 2*(M*(x+a)+(M/x+M/a))

theorem contrast_cost :
    ‖contrast b x a (t,u)‖≤cauchy t*uniformCost M x a := by
  have hp : 0≤M := (abs_nonneg _).trans (hm 0)
  rw [cauchy,uniformCost,inv_mul_eq_div]
  rw [le_div_iff₀ (by positivity)]
  have hs := contrast_small hb hm hx ha ht hu
  have hl := (le_div_iff₀ (sq_pos_of_pos ht)).mp (contrast_tail hb hm hx ha ht hu)
  linarith [show 0≤M*(x+a) by positivity,show 0≤M/x+M/a by positivity]

end UV.ParityFinish

end

/-! Fubini at the common lower endpoint. The anchoring removes
only the real, transfer-independent part of the form factor.
It is used to identify the discontinuity of the same source. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open MeasureTheory.Measure
variable {b : ℝ → ℝ} {x a M : ℝ}
  (hb : Measurable b) (hm : ∀ v,|b v|≤M) (hx : 0<x) (ha : 0<a)
include hb hm hx ha

theorem contrast_int :
    Integrable (contrast b x a) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
  have hh := heat_measurable hb
  have hc : Measurable (contrast b x a) := by
    unfold contrast heatIntegrand parityFeynman;fun_prop
  have hi := ((cauchy_int.mul_const (uniformCost M x a)).integrableOn (s:=Ioi (0:ℝ))).mul_prod
    (integrable_const (1:ℝ) (μ:=volume.restrict (Ioo (0:ℝ) 1)))
  apply hi.mono' hc.aestronglyMeasurable
  have hj : ∀ᵐ p ∂(volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) 1)),
      p∈Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) 1 := by
    rw [ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioo)]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with _ ht
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with _ hu using ⟨ht,hu⟩
  filter_upwards [hj] with p hp
  simp only [mul_one]
  exact contrast_cost hb hm hx ha hp.1 hp.2

theorem contrast_panel {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    ((∫ t in Ioi 0,contrast b x a (t,u) : ℝ):ℂ)=panel b a x u := by
  have hh := (parity_feynman_bounds hu).1
  have he (t : ℝ) : contrast b x a (t,u)=
      parityFeynman u*heatPair b (parityFeynman u*x) (parityFeynman u*a) t := by
    simp only [contrast,heatIntegrand,heatPair]
    ring
  simp_rw [he,integral_const_mul,ofReal_mul,panel_scale b a x hu]
  rw [(heat_pair hb hm (mul_pos hh hx) (mul_pos hh ha)).2,ofReal_mul,ofReal_mul]

def changeHeat (b : ℝ → ℝ) (x a t : ℝ) :=
  parityHeatPolarization b x t-parityHeatPolarization b a t

theorem heat_contrast :
    IntegrableOn (changeHeat b x a) (Ioi 0) ∧
    ((∫ t in Ioi 0,changeHeat b x a t : ℝ):ℂ)=continuation b a x := by
  have hi := contrast_int hb hm hx ha
  have h {z t : ℝ} (hz : 0<z) (ht : 0<t) :
      IntegrableOn (heatIntegrand b z t) (Ioo 0 1) := by
    apply (integrable_const (M/z*t^(-2:ℝ)) (μ:=volume.restrict (Ioo (0:ℝ) 1))).mono'
    · exact (show Continuous (heatIntegrand b z t) by
        unfold heatIntegrand parityFeynman; fun_prop).aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hu => heat_tail hb hm hz ht hu
  have he : changeHeat b x a =ᵐ[volume.restrict (Ioi 0)]
      fun t => ∫ u in Ioo 0 1,contrast b x a (t,u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [changeHeat,heat_form ht,heat_form ht,←integral_sub (h hx ht) (h ha ht)]
    rfl
  obtain ⟨_,hc⟩ := guard_real ha
  obtain ⟨_,hd⟩ := guard_real hx
  refine ⟨hi.integral_prod_left.congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_integral_swap (f:=fun t u => contrast b x a (t,u)) hi,
    ←integral_complex_ofReal,continuation,panel_identity hb hm hc hd]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ hu => contrast_panel hb hm hx ha hu)

end UV.ParityFinish

end

/-! The anchored analytic function is the limit of differences
of the actual bare coefficients at the same proper-time endpoint.
No value is supplied for either coefficient at zero. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

theorem trim_limit {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) :
    Tendsto (fun e => ∫ t in Ioi e,f t) (𝓝[>] (0:ℝ)) (𝓝 (∫ t in Ioi 0,f t)) := by
  have ht : Tendsto (fun e => ∫ t in Ioi 0,(Ioi e).indicator f t) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t in Ioi 0,f t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
      (.of_forall fun e => (hi.indicator measurableSet_Ioi).aestronglyMeasurable) ?_ hi.norm ?_
    · exact .of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0<t from ht))] with e he
    exact (indicator_of_mem he f).symm
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (le_of_lt he))]

variable {n : ℕ} (G : Covariance n) {x a : ℝ}

theorem anchor_limit (hx : 0<x) (ha : 0<a) :
    Tendsto (fun e => ((G.bare x e-G.bare a e:ℝ):ℂ)) (𝓝[>] 0)
      (𝓝 (continuation G.phase a x/((2*Real.pi^2:ℝ):ℂ))) := by
  obtain ⟨hi,he⟩ := heat_contrast G.measurable G.bound hx ha
  rw [←he,←ofReal_div]
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((trim_limit hi).div_const _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he'
  simp only [Function.comp_apply,changeHeat,Covariance.bare,
    integral_sub (heat_cutoff G.measurable G.bound hx he').1
      (heat_cutoff G.measurable G.bound ha he').1,sub_div]

end UV.ParityFinish

end


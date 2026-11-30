import UV.ThermalDuhamelIdentity
import UV.ThermalDuhamelPhysicalBound
import UV.ThermalFreeDiagonal
import Mathlib.Analysis.Calculus.MeanValue

/-! Spectral heat operators in operator norm and the endpoint-integrable
operator-valued Duhamel formula on the full countable spectral space. -/

noncomputable section
namespace UV.ThermalPair.Duhamel
open Real Set MeasureTheory Filter
open scoped ComplexInnerProductSpace Topology
variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def BoundedWeight (w : ι → ℝ) := ∃ D : ℝ, 0≤D ∧ ∀ i, |w i|≤D

/-- The zero alternative totalizes the unused singular endpoint of the
weighted heat family. All positive-time results prove boundedness. -/
private def spectralMap (b : HilbertBasis ι ℂ H) (w : ι → ℝ) : Op H := by
  classical
  exact if h : BoundedWeight w then b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((occupationDiagonal (fun i => (w i:ℂ)) h.choose_spec.1 (fun i => by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using h.choose_spec.2 i)).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap) else 0

private theorem repr_map (b : HilbertBasis ι ℂ H) {w : ι → ℝ} (hw : BoundedWeight w) (x : H) (i : ι) :
    b.repr (spectralMap b w x) i = (w i:ℂ)*b.repr x i := by
  classical
  simp [spectralMap,hw]

private theorem map_norm_le (b : HilbertBasis ι ℂ H) (T : Op H) (w : ι → ℝ) {C : ℝ} (hc : 0≤C)
    (hw : ∀ i, |w i|≤C) (repr : ∀ x i, b.repr (T x) i=(w i:ℂ)*b.repr x i) : ‖T‖≤C := by
  have cw (i) : ‖(w i:ℂ)‖≤C := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hw i
  let M := occupationDiagonal (fun i => (w i:ℂ)) hc cw
  have eq (x : H) : b.repr (T x)=M (b.repr x) := by ext i; exact repr x i
  apply T.opNorm_le_bound hc
  intro x
  rw [←b.repr.norm_map (T x),eq]
  simpa only [b.repr.norm_map] using (M.le_opNorm (b.repr x)).trans
    (mul_le_mul_of_nonneg_right (occupationDiagonal_norm _ hc cw) (norm_nonneg _))

private theorem diff_norm (b : HilbertBasis ι ℂ H) {w v : ι → ℝ} (hw : BoundedWeight w)
    (hv : BoundedWeight v) {C : ℝ} (hc : 0≤C) (diff : ∀ i, |w i-v i|≤C) :
    ‖spectralMap b w-spectralMap b v‖≤C := by
  apply map_norm_le b _ (fun i => w i-v i) hc diff
  intro x i
  rw [ContinuousLinearMap.sub_apply,map_sub]
  change b.repr (spectralMap b w x) i-b.repr (spectralMap b v x) i=_
  rw [repr_map b hw,repr_map b hv,
    Complex.ofReal_sub,sub_mul]

private theorem weighted_bound (b : HilbertBasis ι ℂ H) (E : ι → ℝ) {β B t : ℝ}
    (hB : 0≤B) (hE : ∀ i, 0≤E i+B) (ht : 0<t) (hb : t≤β) (i : ι) :
    |exp (-t*E i)*sqrt (1+(E i+B))| ≤ exp (β*B)*(1+(sqrt t)⁻¹) := by
  obtain ⟨T,ev,bound⟩ := graph_heat_extension b (ContinuousLinearMap.id ℂ H) E ht hb hB hE
  have v := T.le_opNorm (b i)
  rw [ev,norm_smul,Real.norm_eq_abs,ContinuousLinearMap.id_apply,b.orthonormal.norm_eq_one,
    mul_one,mul_one] at v
  apply v.trans (bound.trans ?_)
  have normid : ‖ContinuousLinearMap.id ℂ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right normid (exp_pos _).le)
    (by positivity : 0≤1+(sqrt t)⁻¹)).trans_eq (by ring)

private theorem plain_bound (E : ι → ℝ) {β B t : ℝ} (hB : 0≤B) (hE : ∀ i, 0≤E i+B)
    (ht : 0≤t) (hb : t≤β) (i : ι) : |exp (-t*E i)| ≤ exp (β*B) := by
  rw [abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  nlinarith only [mul_nonneg ht (hE i),mul_le_mul_of_nonneg_right hb hB]

/-- A uniform bound for the derivative of a plain heat factor away from zero. -/
private theorem derivative_factor {α T z B e : ℝ} (hα : 0<α) (hz : α≤z)
    (hT : z≤T) (hB : 0≤B) (he : 0≤e+B) :
    |e| *exp (-z*e) ≤ (α⁻¹+B)*exp (T*B) := by
  let q := e+B
  have hq : 0≤q := he
  have h0 : 0≤z := hα.le.trans hz
  have qe : q*exp (-z*q)≤α⁻¹ := by
    rw [←one_div,le_div_iff₀ hα]
    have h := (mul_le_mul_of_nonneg_right hz hq).trans (show z*q≤exp (z*q) by linarith [add_one_le_exp (z*q)])
    have h' := mul_le_mul_of_nonneg_right h (exp_pos (-z*q)).le
    rw [←exp_add,show z*q+-z*q=0 by ring,exp_zero] at h'
    linarith only [show q*exp (-z*q)*α=(α*q)*exp (-z*q) by ring,h']
  have ae : |e|≤q+B := abs_le.mpr (by dsimp [q]; constructor <;> linarith)
  have p : |e| *exp (-z*q)≤α⁻¹+B := by
    apply (mul_le_mul_of_nonneg_right ae (exp_pos _).le).trans
    rw [add_mul]
    exact add_le_add qe (mul_le_of_le_one_right hB (exp_le_one_iff.mpr (by nlinarith [mul_nonneg h0 hq])))
  calc
    _ = (|e| *exp (-z*q))*exp (z*B) := by
      rw [mul_assoc,←exp_add]; dsimp [q]; congr 2; ring
    _ ≤ _ := mul_le_mul p (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT hB)) (exp_pos _).le (by positivity)

/-- For every positive time where the weighted heat is bounded locally
back to half the time, its full spectral operator is norm-continuous. -/
private theorem weighted_continuousAt (b : HilbertBasis ι ℂ H) (E w : ι → ℝ) {B t : ℝ}
    (hB : 0≤B) (he : ∀ i, 0≤E i+B) (ht : 0<t)
    (hb : ∀ s, 0<s → BoundedWeight (fun i => exp (-s*E i)*w i)) :
    ContinuousAt (fun s => spectralMap b (fun i => exp (-s*E i)*w i)) t := by
  let α := t/4
  have hp : 0<α := by dsimp [α]; positivity
  obtain ⟨D,hD,db⟩ := hb α hp
  let M := D*(α⁻¹+B)*exp ((t+1)*B)
  have hm : 0≤M := by dsimp [M]; positivity
  let S := Icc (2*α) (t+1)
  have below (s : ℝ) (hs : s∈S) : 0<s := by have := hs.1; linarith
  have slope (i : ι) (s : ℝ) (hs : s∈S) :
      ‖exp (-s*E i)*(-E i)*w i‖ ≤ M := by
    have zz := derivative_factor (e:=E i) hp (show α≤s-α by linarith [hs.1])
      (show s-α≤t+1 by linarith [hs.2]) hB (he i)
    have eq : exp (-s*E i)=exp (-α*E i)*exp (-(s-α)*E i) := by rw [←exp_add]; congr 1; ring
    rw [Real.norm_eq_abs,eq,abs_mul,abs_mul,abs_neg,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
    have di := db i
    rw [abs_mul,abs_of_pos (exp_pos _)] at di
    calc
      _ = (exp (-α*E i)*|w i|)*(|E i| *exp (-(s-α)*E i)) := by ring
      _ ≤ D*((α⁻¹+B)*exp ((t+1)*B)) := mul_le_mul di zz (by positivity) hD
      _ = M := by dsimp [M]; ring
  have hbnd (s r : ℝ) (hs : s∈S) (hr : r∈S) :
      ‖spectralMap b (fun i => exp (-s*E i)*w i)-spectralMap b (fun i => exp (-r*E i)*w i)‖≤M*‖s-r‖ := by
    apply diff_norm b (hb s (below s hs)) (hb r (below r hr)) (mul_nonneg hm (norm_nonneg _))
    intro i
    have der (x : ℝ) : HasDerivAt (fun s : ℝ => exp (-s*E i)*w i) (exp (-x*E i)*(-E i)*w i) x := by
      convert (((hasDerivAt_id x).neg.mul_const (E i)).exp.mul_const (w i)) using 1; simp
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ => (der s).hasDerivWithinAt)
      (fun s h => slope i s h) (convex_Icc _ _) hr hs
  have lip : LipschitzOnWith ⟨M,hm⟩ (fun s => spectralMap b (fun i => exp (-s*E i)*w i)) S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa only [dist_eq_norm] using hbnd x y hx hy
  have nb : S∈𝓝 t := Icc_mem_nhds (by dsimp [α]; linarith) (by linarith)
  exact (lip.continuousOn t (mem_of_mem_nhds nb)).continuousAt nb


/-- Heat evolution on a full spectral Hilbert basis, with no trace or
multiplicity assumption. At zero time it acts as the identity. -/
def spectralHeat (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (s : ℝ) : Op H :=
  spectralMap b (fun i => exp (-s*E i))

/-- The shifted square-root graph multiplier composed with heat evolution. -/
def graphSpectralHeat (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (B s : ℝ) : Op H :=
  spectralMap b (fun i => exp (-s*E i)*sqrt (1+(E i+B)))

private theorem bounded_heat (E : ι → ℝ) {B s : ℝ} (hB : 0≤B) (he : ∀ i, 0≤E i+B) (hs : 0≤s) :
    BoundedWeight (fun i => exp (-s*E i)) := ⟨_,(exp_pos _).le,plain_bound E hB he hs le_rfl⟩

private theorem bounded_graph (b : HilbertBasis ι ℂ H) (E : ι → ℝ) {B s : ℝ}
    (hB : 0≤B) (he : ∀ i, 0≤E i+B) (hs : 0<s) :
    BoundedWeight (fun i => exp (-s*E i)*sqrt (1+(E i+B))) :=
  ⟨_,by positivity,weighted_bound b E hB he hs le_rfl⟩

theorem spectralHeat_continuousAt (b : HilbertBasis ι ℂ H) (E : ι → ℝ) {B t : ℝ}
    (hB : 0≤B) (he : ∀ i, 0≤E i+B) (ht : 0<t) : ContinuousAt (spectralHeat b E) t := by
  simpa only [mul_one,spectralHeat] using weighted_continuousAt b E (fun _ => 1) hB he ht
    (fun s h => by simpa only [mul_one] using bounded_heat E hB he h.le)

theorem graphSpectralHeat_continuousAt (b : HilbertBasis ι ℂ H) (E : ι → ℝ) {B t : ℝ}
    (hB : 0≤B) (he : ∀ i, 0≤E i+B) (ht : 0<t) : ContinuousAt (graphSpectralHeat b E B) t :=
  weighted_continuousAt b E _ hB he ht (fun _ h => bounded_graph b E hB he h)

private theorem basis_map (b : HilbertBasis ι ℂ H) (w : ι → ℝ) (hw : BoundedWeight w) (j : ι) :
    spectralMap b w (b j)=(w j:ℂ) • b j := by
  classical
  apply b.repr.injective
  ext i
  rw [repr_map b hw,b.repr.map_smul]
  change (w i:ℂ)*b.repr (b j) i=(w j:ℂ)*b.repr (b j) i
  rw [b.repr_self]
  by_cases hi : i=j
  · subst i; rfl
  · rw [lp.single_apply_ne _ _ _ hi]; simp


theorem spectralHeat_repr (b : HilbertBasis ι ℂ H) (E : ι → ℝ) {B s : ℝ} (hB : 0≤B)
    (he : ∀ i, 0≤E i+B) (hs : 0≤s) (i : ι) (x : H) :
    ⟪b i,spectralHeat b E s x⟫=(exp (-s*E i):ℂ)*⟪b i,x⟫ := by
  simpa only [HilbertBasis.repr_apply_apply] using repr_map b (bounded_heat E hB he hs) x i

theorem spectralHeat_eigen (b : HilbertBasis ι ℂ H) (E : ι → ℝ) {B s : ℝ} (hB : 0≤B)
    (he : ∀ i, 0≤E i+B) (hs : 0≤s) (i : ι) :
    spectralHeat b E s (b i)=(exp (-s*E i):ℂ) • b i :=
  basis_map b _ (bounded_heat E hB he hs) i

theorem graphSpectralHeat_eigen (b : HilbertBasis ι ℂ H) (E : ι → ℝ) {B s : ℝ} (hB : 0≤B)
    (he : ∀ i, 0≤E i+B) (hs : 0<s) (i : ι) :
    graphSpectralHeat b E B s (b i)=((exp (-s*E i)*sqrt (1+(E i+B)):ℝ):ℂ) • b i :=
  basis_map b _ (bounded_graph b E hB he hs) i

theorem spectralHeat_norm (b : HilbertBasis ι ℂ H) (E : ι → ℝ) {B s β : ℝ} (hB : 0≤B)
    (he : ∀ i, 0≤E i+B) (hs : 0≤s) (hb : s≤β) :
    ‖spectralHeat b E s‖≤exp (β*B) :=
  map_norm_le b _ _ (exp_pos _).le (plain_bound E hB he hs hb) (repr_map b (bounded_heat E hB he hs))

theorem graphSpectralHeat_norm (b : HilbertBasis ι ℂ H) (E : ι → ℝ) {B s β : ℝ} (hB : 0≤B)
    (he : ∀ i, 0≤E i+B) (hs : 0<s) (hb : s≤β) :
    ‖graphSpectralHeat b E B s‖ ≤ exp (β*B)*(1+(sqrt s)⁻¹) :=
  map_norm_le b _ _ (by positivity) (weighted_bound b E hB he hs hb) (repr_map b (bounded_graph b E hB he hs))

theorem spectralHeat_zero (b : HilbertBasis ι ℂ H) (E : ι → ℝ) :
    spectralHeat b E 0=1 := by
  have hw : BoundedWeight (fun i => exp (-0*E i)) := ⟨1,by norm_num,fun i => by simp⟩
  ext x
  apply b.repr.injective; ext i
  change b.repr (spectralMap b _ x) i=b.repr x i
  rw [repr_map b hw]; simp

/-- The same full spectral heat used in the Duhamel word satisfies the
semigroup identity including zero length. -/
theorem spectralHeat_add (b : HilbertBasis ι ℂ H) (E : ι → ℝ) {B s τ : ℝ}
    (hB : 0≤B) (he : ∀ i, 0≤E i+B) (hs : 0≤s) (ht : 0≤τ) :
    spectralHeat b E (s+τ)=(spectralHeat b E s).comp (spectralHeat b E τ) := by
  ext x
  apply b.repr.injective; ext i
  change b.repr (spectralMap b _ x) i=b.repr (spectralMap b _ (spectralMap b _ x)) i
  rw [repr_map b (bounded_heat E hB he (add_nonneg hs ht)),repr_map b (bounded_heat E hB he hs),
    repr_map b (bounded_heat E hB he ht),←mul_assoc,←Complex.ofReal_mul,←exp_add]
  congr 3; ring

/-- The graph-regularized insertion splits off any additional plain heat
on the right, with the graph factor fixed independently of time. -/
theorem graphSpectralHeat_add (b : HilbertBasis ι ℂ H) (E : ι → ℝ) {B s τ : ℝ}
    (hB : 0≤B) (he : ∀ i, 0≤E i+B) (hs : 0<s) (ht : 0≤τ) :
    graphSpectralHeat b E B (s+τ)=(graphSpectralHeat b E B s).comp (spectralHeat b E τ) := by
  ext x
  apply b.repr.injective; ext i
  change b.repr (spectralMap b _ x) i=b.repr (spectralMap b _ (spectralMap b _ x)) i
  rw [repr_map b (bounded_graph b E hB he (add_pos_of_pos_of_nonneg hs ht)),
    repr_map b (bounded_graph b E hB he hs),repr_map b (bounded_heat E hB he ht)]
  rw [show -(s+τ)*E i = -s*E i+(-τ*E i) by ring,exp_add]
  push_cast; ring

/-- The retained endpoint singularity is integrable as an operator-norm
Bochner integral even if the heat is only strongly continuous at zero. -/
theorem spectral_product_intervalIntegrable (b : HilbertBasis ι ℂ H) (a : HilbertBasis κ ℂ H)
    (E : ι → ℝ) (F : κ → ℝ) {B D t : ℝ} (hB : 0≤B) (hD : 0≤D)
    (he : ∀ i, 0≤E i+B) (hf : ∀ j, 0≤F j+D) (ht : 0<t) (K : Op H) :
    IntervalIntegrable (fun s => (spectralHeat b E (t-s)).comp (K.comp (graphSpectralHeat a F D s)))
      volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
  let G := fun s => (spectralHeat b E (t-s)).comp (K.comp (graphSpectralHeat a F D s))
  let A := exp (t*B)*‖K‖*exp (t*D)
  have cont : ContinuousOn G (Ioo 0 t) := by
    apply ContinuousOn.clm_comp
    · intro s hs
      exact ((spectralHeat_continuousAt b E hB he (sub_pos.mpr hs.2)).comp
        (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    · exact continuousOn_const.clm_comp (fun s hs => (graphSpectralHeat_continuousAt a F hD hf hs.1).continuousWithinAt)
  have maj : IntegrableOn (fun s => A*short s) (Ioo 0 t) := (short_integrable ht).const_mul _
  apply maj.mono' (cont.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo 0 t) measurableSet_Ioo] with s hs
  have hleft : ‖spectralHeat b E (t-s)‖≤exp (t*B) :=
    spectralHeat_norm b E hB he (sub_nonneg.mpr hs.2.le) (by linarith [hs.1])
  have hr : ‖graphSpectralHeat a F D s‖ ≤ exp (t*D)*(1+(sqrt s)⁻¹) :=
    graphSpectralHeat_norm a F hD hf hs.1 hs.2.le
  have hp := ((spectralHeat b E (t-s)).opNorm_comp_le (K.comp (graphSpectralHeat a F D s))).trans
    (mul_le_mul hleft ((K.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg K)))
      (norm_nonneg _) (exp_pos _).le)
  apply hp.trans
  change _ ≤ A*short s
  rw [show exp (t*B)*(‖K‖*(exp (t*D)*(1+(sqrt s)⁻¹)))=A*(1+(sqrt s)⁻¹) by dsimp [A]; ring]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [A]; positivity)
  apply add_le_add_left
  exact inv_anti₀ (sqrt_pos.mpr (half_pos hs.1)) (sqrt_le_sqrt (by linarith [hs.1]))

variable [CompleteSpace H]

/-- Full two-basis Duhamel identity for a graph-bounded insertion on the
free domain, including the operator-norm Bochner justification. -/
theorem physical_duhamel_family (b : HilbertBasis ι ℂ H) (a : HilbertBasis κ ℂ H)
    (E : ι → ℝ) (F : κ → ℝ) (D : Submodule ℂ H) (u : κ → D) (hu : ∀ j, (u j:H)=a j)
    (A W : D →ₗ[ℂ] H) {B B₀ M : ℝ} (hB : 0≤B) (hB₀ : 0≤B₀) (hM : 0≤M)
    (he : ∀ i, 0≤E i+B) (hf : ∀ j, 0≤F j+B₀) (eig : ∀ j, A (u j)=(F j:ℂ) • a j)
    (form : ∀ x : D, ‖W x‖^2 ≤ M^2*((⟪(x:H),A x⟫).re+(1+B₀)*‖x‖^2))
    (entry : ∀ i j, ⟪b i,W (u j)⟫=((E i-F j:ℝ):ℂ)*⟪b i,a j⟫) :
    ∃ K : Op H, ‖K‖≤M ∧ (∀ j, K (a j)=((sqrt (1+(F j+B₀)))⁻¹:ℝ) • W (u j)) ∧
      ∀ t : ℝ, 0<t → IntervalIntegrable (fun s => (spectralHeat b E (t-s)).comp (K.comp (graphSpectralHeat a F B₀ s))) volume 0 t ∧
      spectralHeat a F t-spectralHeat b E t =
        ∫ s in (0:ℝ)..t, (spectralHeat b E (t-s)).comp (K.comp (graphSpectralHeat a F B₀ s)) := by
  obtain ⟨K,norm,ke⟩ := physical_graph_factor a D u hu A W F hM hf eig form
  refine ⟨K,norm,ke,?_⟩
  intro t ht
  have hi := spectral_product_intervalIntegrable b a E F hB hB₀ he hf ht K
  refine ⟨hi,duhamel_two_bases b a E F ht (spectralHeat b E) (spectralHeat a F)
    (fun s => K.comp (graphSpectralHeat a F B₀ s)) (fun j => W (u j)) ?_ ?_ ?_ entry hi⟩
  · intro s hs i v
    exact spectralHeat_repr b E hB he hs i v
  · intro s hs j
    exact spectralHeat_eigen a F hB₀ hf hs j
  · intro s hs j
    rw [ContinuousLinearMap.comp_apply,graphSpectralHeat_eigen a F hB₀ hf hs,
      K.map_smul,ke,←Complex.coe_smul,smul_smul]
    congr 1
    have nz : sqrt (1+(F j+B₀))≠0 := (sqrt_pos.mpr (by linarith [hf j])).ne'
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr nz]

/-- At a specified positive time the graph factor supplies the absolute Bochner integral. -/
theorem physical_spectral_duhamel (b : HilbertBasis ι ℂ H) (a : HilbertBasis κ ℂ H)
    (E : ι → ℝ) (F : κ → ℝ) (D : Submodule ℂ H) (u : κ → D) (hu : ∀ j, (u j:H)=a j)
    (A W : D →ₗ[ℂ] H) {B B₀ M t : ℝ} (hB : 0≤B) (hB₀ : 0≤B₀) (hM : 0≤M) (ht : 0<t)
    (he : ∀ i, 0≤E i+B) (hf : ∀ j, 0≤F j+B₀) (eig : ∀ j, A (u j)=(F j:ℂ) • a j)
    (form : ∀ x : D, ‖W x‖^2 ≤ M^2*((⟪(x:H),A x⟫).re+(1+B₀)*‖x‖^2))
    (entry : ∀ i j, ⟪b i,W (u j)⟫=((E i-F j:ℝ):ℂ)*⟪b i,a j⟫) :
    ∃ K : Op H, ‖K‖≤M ∧ (∀ j, K (a j)=((sqrt (1+(F j+B₀)))⁻¹:ℝ) • W (u j)) ∧
      IntervalIntegrable (fun s => (spectralHeat b E (t-s)).comp (K.comp (graphSpectralHeat a F B₀ s))) volume 0 t ∧
      spectralHeat a F t-spectralHeat b E t =
        ∫ s in (0:ℝ)..t, (spectralHeat b E (t-s)).comp (K.comp (graphSpectralHeat a F B₀ s)) := by
  obtain ⟨K,hK,ev,allTimes⟩ := physical_duhamel_family b a E F D u hu A W hB hB₀ hM he hf eig form entry
  exact ⟨K,hK,ev,allTimes t ht⟩

end UV.ThermalPair.Duhamel

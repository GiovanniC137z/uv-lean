import UV.MagneticRateMoments
import UV.MagneticRateHeat
import UV.ExpandedRadialOperatorHeatConstruction
import UV.ExpandedRadialSpectralBasis
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Positive

/-! An absolute diagonal estimate stable under multiplication on both
sides. In the integral of each ordered product at least one interval has
length t/(n+1) or more. Its trace is the only trace needed in the bound. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ThermalPair.Duhamel (NuclearCost diagonalTrace diagonalTrace_integral)

def dominatesAt {ι : Type} (a : HilbertBasis ι ℂ ModeSpace) (P : NOp) (c : ℝ) :=
  Summable (fun i => ‖⟪a i,P (a i)⟫_ℂ‖) ∧
    (∑' i,‖⟪a i,P (a i)⟫_ℂ‖) ≤ c

abbrev dominates := dominatesAt modes

/-- Absolute convergence and agreement in every countable Hilbert basis. -/
def basisTrace (P : NOp) (c : ℝ) :=
  ∀ (ι : Type) [Countable ι] (a : HilbertBasis ι ℂ ModeSpace),
    dominatesAt a P c ∧ diagonalTrace a P = diagonalTrace modes P

def cost (P : NOp) (c : ℝ) :=
  ∀ L R : NOp, basisTrace (L*P*R) (‖L‖*c*‖R‖)

variable {W P : NOp} {K t u c d : ℝ}

theorem basisTrace.mono (h : basisTrace P c) (hle : c≤d) : basisTrace P d := by
  intro ι _ a
  exact ⟨⟨(h _ a).1.1,(h _ a).1.2.trans hle⟩,(h _ a).2⟩

theorem scale_diagonal {ι : Type} (a : HilbertBasis ι ℂ ModeSpace) (r : ℝ) (P : NOp) :
    diagonalTrace a (r • P)=r • diagonalTrace a P := by
  unfold diagonalTrace
  rw [←tsum_const_smul'']
  apply tsum_congr
  intro i
  simp only [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,smul_eq_mul]

theorem basisTrace.scale (h : basisTrace P c) (r : ℝ) : basisTrace (r • P) (|r| * c) := by
  intro ι _ a
  refine ⟨?_,by rw [scale_diagonal,scale_diagonal,(h _ a).2]⟩
  have ⟨hs,hb⟩ := (h _ a).1
  unfold dominatesAt
  simp only [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [tsum_mul_left]
  exact ⟨hs.mul_left _,mul_le_mul_of_nonneg_left hb (abs_nonneg _)⟩

theorem basisTrace.integral {F : ℝ → NOp} {B : ℝ → ℝ}
    (hi : Integrable F unitTime) (hb : Integrable B unitTime)
    (h : ∀ᵐ u ∂unitTime,basisTrace (F u) (B u)) :
    basisTrace (∫ u,F u ∂unitTime) (∫ u,B u ∂unitTime) := by
  letI := mode_countable
  intro ι _ a
  have hd := diagonalTrace_integral a hi hb (h.mono fun _ hu => (hu _ a).1)
  have he := diagonalTrace_integral modes hi hb (h.mono fun _ hu => (hu _ modes).1)
  refine ⟨⟨hd.1,hd.2.2⟩,?_⟩
  rw [hd.2.1,he.2.1]
  exact integral_congr_ae (h.mono fun _ hu => (hu _ a).2)

theorem cost.mono (h : cost P c) (hle : c≤d) : cost P d := by
  intro L R
  exact (h L R).mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) (norm_nonneg _))

theorem cost.right (h : cost P c) (hc : 0≤c) (Q : NOp) : cost (P*Q) (c*‖Q‖) := by
  intro L R
  rw [←mul_assoc,mul_assoc (L*P)]
  apply (h L (Q*R)).mono
  exact (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity :
    0≤‖L‖*c)).trans_eq (by ring)

theorem cost.left (h : cost P c) (hc : 0≤c) (Q : NOp) : cost (Q*P) (‖Q‖*c) := by
  intro L R
  rw [←mul_assoc]
  apply (h (L*Q) R).mono
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_mul_le _ _) hc)
    (norm_nonneg R)).trans_eq (by ring)

theorem cost.scale (h : cost P c) (r : ℝ) (hr : 0≤r) : cost (r • P) (r*c) := by
  intro L R
  have he : L*(r • P)*R=r • (L*P*R) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,L.map_smul_of_tower]
  rw [he]
  apply ((h L R).scale r).mono
  rw [abs_of_nonneg hr]
  exact le_of_eq (by ring)

theorem cost.integral {F : ℝ → NOp} {B : ℝ → ℝ}
    (hi : Integrable F unitTime) (hb : Integrable B unitTime)
    (h : ∀ᵐ u ∂unitTime,cost (F u) (B u)) :
    cost (∫ u,F u ∂unitTime) (∫ u,B u ∂unitTime) := by
  letI : SMulCommClass ℝ NOp NOp := ⟨fun r A B => by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.smul_apply]
    exact (A.map_smul_of_tower r (B x)).symm⟩
  letI : IsScalarTower ℝ NOp NOp := ⟨fun _ _ _ => rfl⟩
  intro L R
  have hi' := hi.const_mul L
  have hh := basisTrace.integral (hi'.mul_const R)
    ((hb.const_mul ‖L‖).mul_const ‖R‖) (h.mono fun _ hu => hu L R)
  rw [integral_mul_const_of_integrable hi',integral_const_mul_of_integrable hi,
    integral_mul_const,integral_const_mul] at hh
  exact hh

theorem cost.diagonal (h : cost P c) (hc : 0≤c) : basisTrace P c := by
  have hn : ‖(1:NOp)‖≤1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have hh := h 1 1
  simp only [one_mul,mul_one] at hh
  apply hh.mono
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hn hc) hn (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem cost_heat (ht : 0<t) : cost (normalModeHeat t) (mult t) := by
  intro L R ι _ a
  have h := (heat_nuclear_cost ht).sandwich L R
  exact ⟨h.diagonal a,h.diagonalTrace_eq a modes⟩

def gap (n : ℕ) (t : ℝ) := t/(n+1:ℝ)

theorem gap_pos (n : ℕ) (ht : 0<t) : 0<gap n t := by unfold gap;positivity

theorem gap_cases (n : ℕ) (t u : ℝ) :
    gap (n+1) t≤t-t*u ∨ gap (n+1) t ≤ gap n (t*u) := by
  simp only [gap,Nat.cast_add_one]
  rw [div_le_iff₀ (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  by_cases h : t≤(t-t*u)*((n+1:ℝ)+1)
  · exact .inl h
  exact .inr (by linarith)

theorem product_cost (hW : ‖W‖≤K) (n : ℕ) (ht : 0<t) (hu : u ∈ Ioo (0:ℝ) 1)
    (h : ∀ s,0<s → cost (ordered W n s) (mult (gap n s)*K^n)) :
    cost (normalModeHeat (t-t*u)*W*ordered W n (t*u)) (mult (gap (n+1) t)*K^(n+1)) := by
  have hK : 0≤K := (norm_nonneg _).trans hW
  have hx := mul_pos ht hu.1
  have hg := gap_pos (n+1) ht
  have hc := mult_nonneg hg
  rcases gap_cases n t u with a|a
  · have q := (cost_heat (early ht hu)).mono (mult_antitone hg a)
    apply ((q.right hc W).right (mul_nonneg hc (norm_nonneg _)) _).mono
    rw [mul_assoc,pow_succ']
    exact mul_le_mul_of_nonneg_left (mul_le_mul hW ((ordered_bounds hW n).2 _ hx)
      (norm_nonneg _) hK) hc
  have q := (h _ hx).mono (mul_le_mul_of_nonneg_right (mult_antitone hg a)
    (pow_nonneg hK n))
  apply (q.left (mul_nonneg hc (pow_nonneg hK _)) _).mono
  have hb : ‖normalModeHeat (t-t*u)*W‖≤K :=
    (norm_mul_le _ _).trans ((mul_le_mul (normalModeHeat_contracts _) hW
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [pow_succ']
  exact (mul_le_mul_of_nonneg_right hb (mul_nonneg hc (pow_nonneg hK _))).trans_eq (by ring)

theorem ordered_cost (hW : ‖W‖≤K) (n : ℕ) :
    ∀ t,0<t → cost (ordered W n t) (mult (gap n t)*K^n) := by
  induction n with
  | zero => intro t ht;simpa [ordered,gap] using cost_heat ht
  | succ n ih =>
    intro t ht
    have hb := (density_int n).mul_const (mult (gap (n+1) t)*K^(n+1))
    have h := cost.integral (insert_int W n ht) hb
    rw [integral_mul_const,density_one,one_mul] at h
    apply h
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u hu
    exact (product_cost hW n ht hu ih).scale _ (density_pos n hu.1).le

end UV.HorizontalField

end

/-! Uniform bounds after summing the entire normal spectrum. The linear
factor n+1 in the reciprocal of the longest gap can be absorbed in any
strictly larger radius below the free horizontal decay rate. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


/-- A bounded perturbation of the normal generator on a horizontal
spectral fibre. The diffusivity is M times the identity minus W. -/
structure Medium where
  M : ℝ
  K : ℝ
  D : ℝ
  W : NOp
  norm_le : ‖W‖≤K
  margin : K<D
  decay : D<M

variable (m : Medium) {t T : ℝ}

theorem Medium.nn : 0≤m.K := (norm_nonneg _).trans m.norm_le

theorem Medium.pos : 0<m.D := m.nn.trans_lt m.margin

theorem Medium.center : 0<m.M := m.pos.trans m.decay

theorem Medium.op_est (ht : 0<t) (n : ℕ) : ‖ordered m.W n t‖≤1*m.D^n := by
  rw [one_mul]
  exact ((ordered_bounds m.norm_le n).2 t ht).trans (pow_le_pow_left₀ m.nn m.margin.le n)

theorem enlarge {K D : ℝ} (hp : 0≤K) (h : K<D) (n : ℕ) :
    ((n:ℝ)+1)*K^n≤D/(D-K)*D^n := by
  have hn : 0<D-K := sub_pos.mpr h
  have h' : ((n:ℝ)+1)*K^n*(D-K)≤D^(n+1) := by
    have hb := Finset.single_le_sum
      (f:=fun i => (D-K)^i*K^(n+1-i)*((n+1).choose i:ℝ))
      (fun i (_ : i∈Finset.range (n+1+1)) => by positivity)
      (show 1∈Finset.range (n+1+1) from Finset.mem_range.mpr (by omega))
    dsimp only at hb
    rw [←add_pow,sub_add_cancel,pow_one,Nat.add_sub_cancel,Nat.choose_one_right,
      Nat.cast_add_one] at hb
    exact (by ring : ((n:ℝ)+1)*K^n*(D-K)=(D-K)*K^n*((n:ℝ)+1)).trans_le hb
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,←pow_succ']
  exact h'

theorem multiplicity_local (hT : 0<T) :
    ∃ C : ℝ,0<C ∧ ∀ s,0<s → s≤T → s*mult s≤C := by
  obtain ⟨δ,hδ,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((multiplicity shiftBasis).eventually (gt_mem_nhds (by norm_num : (1:ℝ)/10<1)))
  refine ⟨max 1 (T*mult δ),lt_max_of_lt_left zero_lt_one,?_⟩
  intro s hs hsT
  rcases lt_or_ge s δ with h|h
  · exact (show s*mult s<1 from hu ⟨hs,h⟩).le.trans (le_max_left _ _)
  exact (mul_le_mul hsT (mult_antitone hδ h) (mult_nonneg hs) hT.le).trans (le_max_right _ _)

theorem gap_est {C : ℝ} (hc : 0<C) (h : ∀ s,0<s → s≤T → s*mult s≤C)
    (ht : 0<t) (htu : t≤T) (n : ℕ) :
    mult (gap n t)*m.K^n ≤ (C*(m.D/(m.D-m.K)))/t*m.D^n := by
  have hn : 0<(n:ℝ)+1 := by positivity
  have hg := gap_pos n ht
  have hu : gap n t ≤ t := div_le_self ht.le (by simp)
  have hb := (le_div_iff₀ hg).mpr ((mul_comm _ _).trans_le (h _ hg (hu.trans htu)))
  apply (mul_le_mul_of_nonneg_right hb (pow_nonneg m.nn n)).trans
  calc
    _ = C/t*(((n:ℝ)+1)*m.K^n) := by unfold gap;field_simp
    _ ≤ C/t*(m.D/(m.D-m.K)*m.D^n) :=
      mul_le_mul_of_nonneg_left (enlarge m.nn m.margin n) (by positivity)
    _ = _ := by ring

def entry (A : NOp) (i : ModeIndex) := ⟪modes i,A (modes i)⟫_ℂ

def tr (A : NOp) := ∑' i,entry A i

theorem basis_est (hT : 0<T) :
    ∃ B : ℝ,0<B ∧ ∀ t,0<t → t≤T → ∀ n,
      basisTrace (ordered m.W n t) (B/t*m.D^n) := by
  obtain ⟨C,hC,h⟩ := multiplicity_local hT
  have hp := m.pos
  have hd := sub_pos.mpr m.margin
  refine ⟨C*(m.D/(m.D-m.K)),by positivity,?_⟩
  intro t ht hT n
  apply ((ordered_cost m.norm_le n t ht).mono (gap_est m hC h ht hT n)).diagonal
  positivity

theorem trace_est (hT : 0<T) :
    ∃ B : ℝ,0<B ∧ ∀ t,0<t → t≤T → ∀ n,
      dominates (ordered m.W n t) (B/t*m.D^n) := by
  letI := mode_countable
  obtain ⟨B,hB,h⟩ := basis_est m hT
  exact ⟨B,hB,fun t ht hT n => (h t ht hT n _ modes).1⟩

theorem dominates.trace_le {A : NOp} {c : ℝ} (h : dominates A c) : ‖tr A‖ ≤ c :=
  (norm_tsum_le_tsum_norm h.1).trans h.2

theorem trace_zero (ht : 0<t) :
    tr (normalModeHeat t)=(mult t : ℂ) := by
  have h (i : ModeIndex) : entry (normalModeHeat t) i=(exp (-t*modeRate i):ℂ) := by
    rw [entry,heat_on_mode ht,inner_smul_right,inner_self_eq_norm_sq_to_K,
      modes.orthonormal.norm_eq_one]
    simp
  simp_rw [tr,h]
  rw [←Complex.ofReal_tsum,(canonical_trace ht).tsum_eq]

end UV.HorizontalField

end

/-! The fibre evolution is integrated over the continuous horizontal plane
and over every Landau level in the other plane. The free comparison uses
two continuous planes. The moment series is summed in operator norm
before any normal endpoint is contracted. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable (m : Medium) {t x b : ℝ}

def fibre (m : Medium) (x t : ℝ) : NOp :=
  ∑' n,poisson m.M t n x • ordered m.W n t

def bandHeat (m : Medium) (B : Band b) (t : ℝ) : NOp :=
  B.scale • ∫ x,fibre m x t ∂B.μ

def lossOp (m : Medium) (b t : ℝ) : NOp :=
  bandHeat m (horizontal 0) t - bandHeat m (horizontal b) t

theorem fibre_major (ht : 0<t) (hx : 0≤x) (n : ℕ) :
    ‖poisson m.M t n x • ordered m.W n t‖ ≤ m.D^n*poisson m.M t n x := by
  rw [norm_smul,Real.norm_of_nonneg (poisson_nn _ ht hx _),mul_comm (poisson m.M t n x)]
  have h := m.op_est ht n
  rw [one_mul] at h
  exact mul_le_mul_of_nonneg_right h (poisson_nn _ ht hx n)

theorem fibre_sum (ht : 0<t) (hx : 0≤x) :
    HasSum (fun n => poisson m.M t n x • ordered m.W n t) (fibre m x t) :=
  (Summable.of_norm_bounded (poisson_sum m.M t x m.D).summable (fibre_major m ht hx)).hasSum

theorem fibre_est (ht : 0<t) (hx : 0≤x) :
    ‖fibre m x t‖ ≤ exp (-(t*(m.M-m.D))*x) := by
  have hp := poisson_sum m.M t x m.D
  have h := hp.summable.of_nonneg_of_le (fun n => norm_nonneg _) (fibre_major m ht hx)
  exact (norm_tsum_le_tsum_norm h).trans
    ((h.tsum_le_tsum (fibre_major m ht hx) hp.summable).trans_eq hp.tsum_eq)

theorem fibre_integrable (B : Band b) (ht : 0<t) :
    Integrable (fun x => fibre m x t) B.μ := by
  letI : SecondCountableTopologyEither ℝ NOp := ⟨Or.inl inferInstance⟩
  refine (B.finite _ (mul_pos ht (sub_pos.mpr m.decay))).mono' ?_
    (B.support.mono fun _ hx => fibre_est m ht hx)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f:=fun N x => ∑ n∈Finset.range N,poisson m.M t n x • ordered m.W n t) ?_
    (B.support.mono fun _ hx => (fibre_sum m ht hx).tendsto_sum_nat)
  intro N
  exact (show Continuous (fun x => ∑ n∈Finset.range N,poisson m.M t n x • ordered m.W n t) by
    unfold poisson;fun_prop).aestronglyMeasurable

theorem band_sum (B : Band b) (ht : 0<t) :
    HasSum (fun n => moment B m.M t n • ordered m.W n t) (bandHeat m B t) := by
  letI : SecondCountableTopologyEither ℝ NOp := ⟨Or.inl inferInstance⟩
  have hh : HasSum
      (fun n => ∫ x,poisson m.M t n x • ordered m.W n t ∂B.μ)
      (∫ x,fibre m x t ∂B.μ) := by
    apply hasSum_integral_of_dominated_convergence (fun n x => m.D^n*poisson m.M t n x)
    · intro n
      exact (show Continuous (fun x => poisson m.M t n x • ordered m.W n t) by
        unfold poisson;fun_prop).aestronglyMeasurable
    · exact fun n => B.support.mono fun _ hx => fibre_major m ht hx n
    · exact .of_forall fun x => (poisson_sum m.M t x m.D).summable
    · simp_rw [(poisson_sum m.M t _ m.D).tsum_eq]
      exact B.finite _ (mul_pos ht (sub_pos.mpr m.decay))
    exact B.support.mono fun _ hx => fibre_sum m ht hx
  refine (hh.const_smul B.scale).congr_fun ?_
  intro n
  rw [moment,integral_smul_const,mul_smul]

theorem loss_sum_op (ht : 0<t) (b : ℝ) :
    HasSum (fun n => momentLoss b m.M t n • ordered m.W n t) (lossOp m b t) := by
  simp only [momentLoss,sub_smul,lossOp]
  exact (band_sum m (horizontal 0) ht).sub (band_sum m (horizontal b) ht)

theorem horizontal_quadratic (ht : 0<t) :
    Tendsto (fun b : ℝ => (b^2)⁻¹ • lossOp m b t)
      (𝓝[≠] 0) (𝓝 (scalarMagneticQuadratic • normalModeHeat t)) := by
  apply (moment_quadratic (A:=fun n => ordered m.W n t) ht m.pos m.decay
    (m.op_est ht)).congr'
  exact .of_forall fun b => congrArg ((b^2)⁻¹ • ·) (loss_sum_op m ht b).tsum_eq

theorem magnetic_series (ht : 0<t) (h : |b*(t*(m.M+m.D))|<analyticLoss.radius) :
    HasSum (fun k => b^(k+2) • ((analyticLoss.coeff k*t^k) •
      word m.M (fun n => ordered m.W n t) k)) (lossOp m b t) := by
  rw [←(loss_sum_op m ht b).tsum_eq]
  exact analyticLoss.lift ht m.pos m.decay (m.op_est ht) h

end UV.HorizontalField

end

/-! Normal traces of the magnetic series. The summability estimate is
on the Cartesian product of insertion orders and normal eigenvectors.
It justifies exchanging the two sums, including at nonzero field. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {t b : ℝ} (m : Medium)

theorem moment_abs (ht : 0<t) (b : ℝ) :
    Summable (fun n => |momentLoss b m.M t n| * m.D^n) := by
  have hm := m.pos
  have h : |m.D|<m.M := (abs_of_pos hm).trans_lt m.decay
  have hs := (moment_sum (horizontal 0) ht h).summable.add
    (moment_sum (horizontal b) ht h).summable
  apply hs.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hm.le _))
  intro n
  dsimp only
  rw [mul_comm,←mul_add,momentLoss]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hm.le _)
  simpa only [abs_of_nonneg (moment_nn (horizontal 0) m.M ht n),
    abs_of_nonneg (moment_nn (horizontal b) m.M ht n)] using
    abs_sub (moment (horizontal 0) m.M t n) (moment (horizontal b) m.M t n)

open UV.ThermalPair.Duhamel (diagonalTrace)

variable {ι : Type} (a : HilbertBasis ι ℂ ModeSpace)

def entryAt (A : NOp) (i : ι) := ⟪a i,A (a i)⟫_ℂ

theorem entry_series {P : ℕ → NOp} {A : NOp} (h : HasSum P A) (i : ι) :
    HasSum (fun n => entryAt a (P n) i) (entryAt a A i) := by
  exact ((ContinuousLinearMap.apply ℂ ModeSpace (a i)).hasSum h).mapL
    (innerSL ℂ (a i))

theorem trace_series {P : ℕ → NOp} {A : NOp} {B : ℕ → ℝ}
    (h : HasSum P A) (hs : Summable B) (hb : ∀ n,dominatesAt a (P n) (B n)) :
    Summable (fun i => ‖entryAt a A i‖) ∧ HasSum (fun n => diagonalTrace a (P n)) (diagonalTrace a A) := by
  let f (n : ℕ) (i : ι) := entryAt a (P n) i
  let d := fun p : ℕ × ι => ‖f p.1 p.2‖
  have hrow (n : ℕ) : Summable (fun i => d (n,i)) := (hb n).1
  have hsums : Summable (fun n => ∑' i,d (n,i)) :=
    hs.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun n => (hb n).2
  have hd : Summable d :=
    (summable_prod_of_nonneg (f:=d) (fun _ => norm_nonneg _)).2 ⟨hrow,hsums⟩
  have he (i) : (∑' n,f n i)=entryAt a A i := (entry_series a h i).tsum_eq
  have hc : Summable (fun i => ∑' n,d (n,i)) := hd.prod_symm.prod
  constructor
  · apply hc.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [←he i]
    exact norm_tsum_le_tsum_norm (hd.prod_symm.prod_factor i)
  have hh : Summable (Function.uncurry f) := hd.of_norm
  have ht : HasSum (fun n => diagonalTrace a (P n)) (∑' n,∑' i,f n i) := hh.prod.hasSum
  rw [←hh.tsum_comm] at ht
  simp_rw [he] at ht
  exact ht

theorem horizontal_trace (ht : 0<t) (b : ℝ) :
    Summable (fun i => ‖entry (lossOp m b t) i‖) ∧
      HasSum (fun n => momentLoss b m.M t n • tr (ordered m.W n t)) (tr (lossOp m b t)) := by
  letI := mode_countable
  obtain ⟨B,_,hb⟩ := basis_est m ht
  have hd (n : ℕ) : basisTrace (momentLoss b m.M t n • ordered m.W n t)
      (B/t*(|momentLoss b m.M t n| * m.D^n)) := by
    exact ((hb t ht le_rfl n).scale _).mono (le_of_eq (by ring))
  have hr := trace_series modes (loss_sum_op m ht b) ((moment_abs m ht b).mul_left (B/t))
    (fun n => (hd n _ modes).1)
  refine ⟨hr.1,hr.2.congr_fun ?_⟩
  intro n
  exact (scale_diagonal modes _ _).symm

/-- The complete heat loss has an absolutely summable diagonal in every
countable orthonormal basis and the same trace in all of them. -/
theorem horizontal_basis_trace [Countable ι] (ht : 0<t) (b : ℝ) :
    Summable (fun i => ‖entryAt a (lossOp m b t) i‖) ∧
      diagonalTrace a (lossOp m b t)=tr (lossOp m b t) := by
  obtain ⟨B,_,hb⟩ := basis_est m ht
  have hd (n : ℕ) : basisTrace (momentLoss b m.M t n • ordered m.W n t)
      (B/t*(|momentLoss b m.M t n| * m.D^n)) :=
    ((hb t ht le_rfl n).scale _).mono (le_of_eq (by ring))
  have hr := trace_series a (loss_sum_op m ht b) ((moment_abs m ht b).mul_left (B/t))
    (fun n => (hd n _ a).1)
  refine ⟨hr.1,hr.2.unique ?_⟩
  apply (horizontal_trace m ht b).2.congr_fun
  intro n
  rw [(hd n _ a).2,scale_diagonal]
  rfl

def traceWord (m : Medium) (k : ℕ) (t : ℝ) :=
  word m.M (fun n => tr (ordered m.W n t)) k

def traceCoefficient (m : Medium) (k : ℕ) (t : ℝ) :=
  (analyticLoss.coeff k*t^k) • traceWord m k t

theorem horizontal_series (ht : 0<t) (h : |b*(t*(m.M+m.D))|<analyticLoss.radius) :
    HasSum (fun k => b^(k+2) • traceCoefficient m k t) (tr (lossOp m b t)) := by
  obtain ⟨B,_,hb⟩ := trace_est m ht
  rw [←(horizontal_trace m ht b).2.tsum_eq]
  exact analyticLoss.lift (A:=fun n => tr (ordered m.W n t)) (C:=B/t)
    ht m.pos m.decay (fun n => (hb t ht le_rfl n).trace_le) h

theorem traceWord_zero (ht : 0<t) : traceWord m 0 t=(mult t:ℂ) := by
  simp [traceWord,word,shiftTerm,ordered,trace_zero ht]

theorem traceWord_bound {B : ℝ}
    (h : ∀ n,dominates (ordered m.W n t) (B/t*m.D^n)) (k : ℕ) :
    ‖traceWord m k t‖ ≤ B/t*(m.M+m.D)^k := by
  rw [traceWord,word,←shift_mass m.center.le m.pos.le,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun n _ => ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (h n).trace_le (abs_nonneg _)).trans_eq (by ring)

end UV.HorizontalField

end

/-! Dominated short-time limit for the actual heat trace and absolute
proper-time integrability of each higher magnetic coefficient. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable (m : Medium) {b B t : ℝ}

theorem ordered_tr_meas (n : ℕ) :
    AEStronglyMeasurable (fun t => tr (ordered m.W n t)) unitTime := by
  letI := mode_countable
  let f (s : Finset ModeIndex) (t : ℝ) := ∑ i∈s,entry (ordered m.W n t) i
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ModeIndex)) (f:=f)
  · intro s
    have h := (ordered_bounds m.norm_le n).1.mono
      (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from Ioo_subset_Ioi_self)
    have hc (i : ModeIndex) : Continuous (fun A : NOp => entry A i) := by
      unfold entry
      fun_prop
    have hh : ContinuousOn (f s) (Ioo 0 1) :=
      continuousOn_finset_sum _ fun i _ => (hc i).comp_continuousOn h
    exact hh.aestronglyMeasurable measurableSet_Ioo
  obtain ⟨_,_,hb⟩ := trace_est m zero_lt_one
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with t ht
  exact (hb t ht.1 ht.2.le n).1.of_norm.hasSum

theorem trace_meas (k : ℕ) :
    AEStronglyMeasurable (fun t => t⁻¹ • traceCoefficient m k t) unitTime := by
  have h : AEStronglyMeasurable (traceWord m k) unitTime := by
    unfold traceWord word
    exact Finset.aestronglyMeasurable_fun_sum _ fun n _ =>
      (ordered_tr_meas m n).const_smul _
  exact measurable_id.inv.aestronglyMeasurable.smul
    ((measurable_const.mul (measurable_id.pow_const k)).aestronglyMeasurable.smul h)

theorem coefficient_bound (ht : 0<t)
    (h : ∀ n,dominates (ordered m.W n t) (B/t*m.D^n)) (k : ℕ) :
    ‖traceCoefficient m k t‖ ≤ |analyticLoss.coeff k| * t^k * (B/t*(m.M+m.D)^k) := by
  rw [traceCoefficient,norm_smul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg
    (pow_nonneg ht.le k)]
  exact mul_le_mul_of_nonneg_left (traceWord_bound m h k) (by positivity)

theorem higher_integrable (k : ℕ) (hk : 2≤k) :
    IntegrableOn (fun t => t⁻¹ • traceCoefficient m k t) (Ioo 0 1) := by
  obtain ⟨C,hc,h⟩ := trace_est m zero_lt_one
  have hp := m.center
  have hd := m.pos
  apply (integrable_const (|analyticLoss.coeff k| * C*(m.M+m.D)^k) (μ:=unitTime)).mono'
    (trace_meas m k)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with t ht
  have ht' := ht.1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
  apply (mul_le_mul_of_nonneg_left (coefficient_bound m ht' (h t ht' ht.2.le) k)
    (inv_nonneg.mpr ht'.le)).trans
  have he := pow_le_pow_of_le_one ht'.le ht.2.le hk
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (abs_nonneg (analyticLoss.coeff k)))
    (by positivity : 0≤C/t*(m.M+m.D)^k)) (inv_nonneg.mpr ht'.le)).trans_eq (by field_simp)

def scaledTerm (m : Medium) (b t : ℝ) (k : ℕ) : ℂ :=
  t • (b^(k+2) • traceCoefficient m k t)

def fieldMajor (m : Medium) (b C t : ℝ) (k : ℕ) :=
  b^2*C*‖(|b| * (t*(m.M+m.D)))^k*analyticLoss.coeff k‖

theorem scaled_est (ht : 0<t)
    (h : ∀ n,dominates (ordered m.W n t) (B/t*m.D^n)) (b : ℝ) (k : ℕ) :
    ‖scaledTerm m b t k‖ ≤ fieldMajor m b B t k := by
  have hp := m.center
  have hd := m.pos
  rw [scaledTerm,norm_smul,norm_smul,Real.norm_of_nonneg ht.le,norm_pow,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (coefficient_bound m ht h k) (pow_nonneg (abs_nonneg b) _)) ht.le).trans_eq
  rw [fieldMajor,norm_mul,Real.norm_of_nonneg (by positivity :
    0≤(|b| * (t*(m.M+m.D)))^k),Real.norm_eq_abs,mul_pow,mul_pow,pow_add,sq_abs]
  field_simp

theorem fieldMajor_mono (b : ℝ) (hB : 0<B) {s : ℝ} (hs : 0<s) (hst : s≤t) (k : ℕ) :
    fieldMajor m b B s k ≤ fieldMajor m b B t k := by
  have hp := m.center
  have hd := m.pos
  have ht := hs.trans_le hst
  unfold fieldMajor
  rw [norm_mul,norm_mul _ (analyticLoss.coeff k),
    Real.norm_of_nonneg (by positivity : 0≤(|b| * (s*(m.M+m.D)))^k),
    Real.norm_of_nonneg (by positivity : 0≤(|b| * (t*(m.M+m.D)))^k)]
  gcongr

theorem scaled_term_limit (b : ℝ) (k : ℕ) :
    Tendsto (fun t : ℝ => scaledTerm m b t k) (𝓝[>] 0)
      (𝓝 (if k=0 then ((b^2/(60*(4*π)^2):ℝ):ℂ) else 0)) := by
  by_cases hk : k=0
  · subst k
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((multiplicity shiftBasis).const_mul (b^2*scalarMagneticQuadratic))
    rw [if_pos rfl,show b^2/(60*(4*π)^2)=b^2*scalarMagneticQuadratic*(1/10) by
      unfold scalarMagneticQuadratic;ring]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [scaledTerm,traceCoefficient,traceWord_zero m ht,analyticLoss.leading,
      Function.comp_apply,pow_zero,mul_one,zero_add,Complex.real_smul,Complex.ofReal_mul,mult]
    ring
  rw [if_neg hk]
  obtain ⟨C,_,h⟩ := trace_est m zero_lt_one
  have hc : Continuous (fun t => fieldMajor m b C t k) := by unfold fieldMajor;fun_prop
  have hz : fieldMajor m b C 0 k=0 := by simp [fieldMajor,zero_pow hk]
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [hz] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact scaled_est m ht.1 (h t ht.1 ht.2.le) b k

theorem full_short_time (b : ℝ) :
    Tendsto (fun t : ℝ => t • tr (lossOp m b t)) (𝓝[>] 0)
      (𝓝 ((b^2/(60*(4*π)^2):ℝ):ℂ)) := by
  obtain ⟨C,hC,h⟩ := trace_est m zero_lt_one
  have hc : Continuous (fun t : ℝ => |b*(t*(m.M+m.D))|) := by fun_prop
  have hδ : ∀ᶠ t : ℝ in 𝓝[>] 0, |b*(t*(m.M+m.D))|<analyticLoss.radius :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using analyticLoss.pos))
  obtain ⟨τ,hτ,hb⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and hδ).exists
  have hτ' : 0<τ := hτ
  have hb' : |(|b| * (τ*(m.M+m.D)))| < analyticLoss.radius := by
    rw [abs_mul,abs_abs]
    rwa [abs_mul] at hb
  have hs := (analyticLoss.series _ hb').summable.norm.mul_left (b^2*C)
  have hl : Tendsto (fun t => ∑' k,scaledTerm m b t k) (𝓝[>] 0)
      (𝓝 (∑' k : ℕ,if k=0 then ((b^2/(60*(4*π)^2):ℝ):ℂ) else 0)) := by
    apply tendsto_tsum_of_dominated_convergence hs (scaled_term_limit m b)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT hτ'] with t ht hu k
    exact (scaled_est m ht.1 (h t ht.1 ht.2.le) b k).trans
      (fieldMajor_mono m b hC ht.1 hu.2.le k)
  simp at hl
  push_cast
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,hδ] with t ht hbt
  exact ((horizontal_series m ht hbt).const_smul t).tsum_eq

end UV.HorizontalField

end

/-! Use arbitrary positive trace-class preparations, presented as
positive summable mixtures of unit vectors. The vectors need not be
normal eigenmodes. No dependence of the preparation on b is allowed. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open private unit_entry from UV.MagneticPreparation

variable (m : Medium) {ι : Type*} {p : ι → ℝ} {v : ι → ModeSpace}

theorem read_quadratic {t : ℝ} (ht : 0<t) (hs : Summable p) (hv : ∀ i, ‖v i‖=1) :
    Tendsto (fun b : ℝ => prepared p v (lossOp m b t) / b^2) (𝓝[≠] 0)
      (𝓝 (scalarMagneticQuadratic * prepared p v (normalModeHeat t))) := by
  have smul (a : ℝ) (A : NOp) : prepared p v (a • A) = a * prepared p v A := by
    unfold prepared
    rw [←tsum_mul_left]
    apply tsum_congr
    intro i
    rw [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,
      Complex.re_ofReal_mul,mul_left_comm]
  have lim := horizontal_quadratic m ht
  let M := ‖scalarMagneticQuadratic • normalModeHeat t‖ + 1
  have h : Tendsto (fun b : ℝ => prepared p v ((b^2)⁻¹ • lossOp m b t)) (𝓝[≠] 0)
      (𝓝 (prepared p v (scalarMagneticQuadratic • normalModeHeat t))) := by
    apply tendsto_tsum_of_dominated_convergence (hs.norm.mul_right M)
    · intro i
      have he : Continuous (fun A : NOp => p i * (⟪v i,A (v i)⟫_ℂ).re) := by fun_prop
      exact he.continuousAt.tendsto.comp lim
    filter_upwards [lim.norm.eventually (gt_mem_nhds (lt_add_one _))] with b hb i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((unit_entry _ _ (hv i)).trans (le_of_lt hb)) (norm_nonneg _)
  simpa only [smul,div_eq_inv_mul] using h


theorem prepared_coefficient (hs : Summable p) (hp : ∀ i,0≤p i) (hn : ∃ i,0<p i)
    (hv : ∀ i, ‖v i‖=1) {T : ℝ} (hT : 0<T) :
    (∀ t : ℝ, 0<t → Tendsto (fun b => prepared p v (lossOp m b t)/b^2) (𝓝[≠] 0)
      (𝓝 (scalarMagneticQuadratic * prepared p v (normalModeHeat t)))) ∧
    ¬IntegrableOn (fun t => scalarMagneticQuadratic * prepared p v (normalModeHeat t)/t)
      (Ioc 0 T) := by
  exact ⟨fun _ ht => read_quadratic m ht hs hv,normalMode_divergence hs hp hn hv hT⟩

end UV.HorizontalField

end

/-! Remove the scalar damping exp(−t M x) on the horizontal spectral
fibre x. The resulting Volterra equation has bounded perturbation x W.
All products keep the order of the normal heat and the insertions. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {x t T : ℝ} (m : Medium) (v : ModeSpace)

theorem contraction (u : ℝ) (v : ModeSpace) : ‖normalModeHeat u v‖≤‖v‖ :=
  ((normalModeHeat u).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _)
    (normalModeHeat_contracts _))

theorem joint_heat :
    Continuous (fun p : ℝ × ModeSpace => normalModeHeat p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hh : Tendsto (fun z : ℝ × ModeSpace => normalModeHeat z.1 p.2)
      (𝓝 p) (𝓝 (normalModeHeat p.1 p.2)) :=
    ((normalModeHeat_continuous p.2).comp continuous_fst).continuousAt
  have hz : Tendsto (fun z : ℝ × ModeSpace => ‖z.2-p.2‖) (𝓝 p) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℝ × ModeSpace => ‖z.2-p.2‖) by fun_prop).tendsto p
  have hd : Tendsto (fun z : ℝ × ModeSpace =>
      normalModeHeat z.1 z.2 - normalModeHeat z.1 p.2) (𝓝 p) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    exact .of_forall fun z => by rw [←map_sub];exact contraction _ _
  simpa only [sub_add_cancel,zero_add] using hd.add hh

def correction (m : Medium) (x : ℝ) (v : ModeSpace) (n : ℕ) (t : ℝ) :=
  ((t*x)^n/(n.factorial:ℝ)) • ordered m.W n t v

def evolved (m : Medium) (x : ℝ) (v : ModeSpace) (t : ℝ) :=
  ∑' n,correction m x v n t

def convolution (A : NOp) (z : ℝ → ModeSpace) (t s : ℝ) :=
  normalModeHeat (t-s) (A (z s))

theorem correction_zero (x : ℝ) (t : ℝ) :
    correction m x v 0 t=normalModeHeat t v := by
  simp [correction,ordered]

theorem correction_start (x : ℝ) (n : ℕ) : correction m x v (n+1) 0=0 := by
  simp [correction,zero_pow (Nat.succ_ne_zero _)]

theorem correction_bound (hx : 0≤x) (n : ℕ) (ht : 0≤t) :
    ‖correction m x v n t‖ ≤ (t*x*m.K)^n/(n.factorial:ℝ)*‖v‖ := by
  have hK := m.nn
  rcases ht.eq_or_lt with he|hp
  · subst t
    cases n with
    | zero => simp [correction_zero,heat_zero]
    | succ k => rw [correction_start,norm_zero];positivity
  rw [correction,norm_smul,Real.norm_of_nonneg (by positivity :
    0≤(t*x)^n/(n.factorial:ℝ)),mul_pow (t*x)]
  have h := ((ordered m.W n t).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((ordered_bounds m.norm_le n).2 t hp) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (by positivity :
    0≤(t*x)^n/(n.factorial:ℝ))).trans_eq (by ring)

theorem correction_cont (hx : 0≤x) (n : ℕ) :
    ContinuousOn (correction m x v n) (Ici 0) := by
  cases n with
  | zero =>
    simp_rw [show correction m x v 0=(fun t => normalModeHeat t v) from
      funext (correction_zero m v x)]
    exact (normalModeHeat_continuous v).continuousOn
  | succ n =>
    intro t ht
    rcases (show 0≤t from ht).eq_or_lt with h|hp
    · subst t
      rw [ContinuousWithinAt,correction_start]
      have hc : Continuous (fun t => (t*x*m.K)^(n+1)/((n+1).factorial:ℝ)*‖v‖) := by
        fun_prop
      have hz := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ici 0))
      simp only [zero_mul,zero_pow (Nat.succ_ne_zero _),zero_div] at hz
      apply squeeze_zero_norm' _ hz
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact correction_bound m v hx _ hs
    have hc := (ordered_bounds m.norm_le (n+1)).1.continuousAt (Ioi_mem_nhds hp)
    exact ((show ContinuousAt (fun s => (s*x)^(n+1)/((n+1).factorial:ℝ)) t by
      fun_prop).smul (hc.clm_apply continuousAt_const)).continuousWithinAt

theorem correction_majorant (hx : 0≤x) (n : ℕ) (ht : t ∈ Icc 0 T) :
    ‖correction m x v n t‖ ≤ (T*x*m.K)^n/(n.factorial:ℝ)*‖v‖ := by
  have hK := m.nn
  have h0 := ht.1
  apply (correction_bound m v hx n h0).trans
  gcongr
  exact ht.2

theorem correction_sum (hx : 0≤x) (ht : 0≤t) :
    HasSum (fun n => correction m x v n t) (evolved m x v t) :=
  (Summable.of_norm_bounded ((Real.summable_pow_div_factorial (t*x*m.K)).mul_right ‖v‖)
    (fun n => correction_bound m v hx n ht)).hasSum

theorem evolved_cont (hx : 0≤x) (T : ℝ) :
    ContinuousOn (evolved m x v) (Icc 0 T) :=
  continuousOn_tsum (fun n => (correction_cont m v hx n).mono Icc_subset_Ici_self)
    ((Real.summable_pow_div_factorial (T*x*m.K)).mul_right ‖v‖)
    (fun n _ ht => correction_majorant m v hx n ht)

theorem evolved_start (x : ℝ) : evolved m x v 0=v := by
  have hh : HasSum (fun n => correction m x v n 0) (correction m x v 0 0) := by
    simpa using (finite_row (k:=0) (f:=fun n => correction m x v n 0) (by
      intro n hn
      cases n with
      | zero => exact False.elim ((lt_irrefl 0) hn)
      | succ n => exact correction_start m v x n))
  simpa [correction_zero,heat_zero] using hh.tsum_eq

theorem fibre_evolved (hx : 0≤x) (ht : 0<t) :
    fibre m x t v=exp (-(t*m.M)*x) • evolved m x v t := by
  have h := (ContinuousLinearMap.apply ℂ ModeSpace v).hasSum (fibre_sum m ht hx)
  apply h.unique
  refine ((correction_sum m v hx ht.le).const_smul (exp (-(t*m.M)*x))).congr_fun ?_
  intro n
  simp only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,poisson,
    correction,mul_smul]

end UV.HorizontalField

end

/-! The insertion series solves the actual vector-valued Duhamel equation
on every finite interval. In particular it is determined by the normal
heat generator and the given rate, independently of a path law. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable (m : Medium) (v : ModeSpace) {x t T : ℝ}

def kick (m : Medium) (x : ℝ) : NOp := x • m.W

theorem heat_apply_cont {τ : ℝ → ℝ} {z : ℝ → ModeSpace} {s : Set ℝ}
    (ht : ContinuousOn τ s) (hz : ContinuousOn z s) :
    ContinuousOn (fun r => normalModeHeat (τ r) (z r)) s := by
  intro y hy
  have he := ((normalModeHeat_continuous (z y)).continuousAt
    (x:=τ y)).tendsto.comp (ht y hy).tendsto
  have hn := ((hz y hy).tendsto.sub_const (z y)).norm
  rw [sub_self,norm_zero] at hn
  have hd : Tendsto (fun r => normalModeHeat (τ r) (z r) - normalModeHeat (τ r) (z y))
      (𝓝[s] y) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hn
    exact .of_forall fun _ => by rw [←map_sub];exact contraction _ _
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hd.add he

theorem convolution_cont {A : NOp} {z : ℝ → ModeSpace} {s : Set ℝ}
    (hc : ContinuousOn z s) (t : ℝ) : ContinuousOn (convolution A z t) s :=
  by
    unfold convolution
    exact heat_apply_cont (τ:=fun r => t-r) (z:=fun r => A (z r))
      (by fun_prop) (A.continuous.comp_continuousOn hc)

theorem correction_succ (x : ℝ) (ht : 0<t) (n : ℕ) :
    correction m x v (n+1) t = ∫ s in (0:ℝ)..t,
      convolution (kick m x) (correction m x v n) t s := by
  let F := convolution (kick m x) (correction m x v n) t
  have he : t • (∫ u,F (t*u) ∂unitTime) = ∫ s in (0:ℝ)..t,F s := by
    rw [unitTime,setIntegral_congr_set Ioo_ae_eq_Ioc,
      ←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.smul_integral_comp_mul_left,
      mul_zero,mul_one]
  rw [←he,correction,ordered,ContinuousLinearMap.integral_apply (insert_int m.W n ht),
    ←integral_smul,←integral_smul]
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  simp only [F,convolution,kick,correction,insert,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,(normalModeHeat _).map_smul_of_tower,m.W.map_smul_of_tower,←mul_smul]
  congr 1
  rw [density,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ,mul_pow,mul_pow]
  field_simp
  ring

theorem convolution_majorant (hx : 0≤x) (_ht : 0<t) (n : ℕ) {s : ℝ} (hs : s ∈ Ioc 0 t) :
    ‖convolution (kick m x) (correction m x v n) t s‖ ≤
      ‖kick m x‖ * ((t*x*m.K)^n/(n.factorial:ℝ)*‖v‖) :=
  (contraction _ _).trans (((kick m x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (correction_majorant m v hx n ⟨hs.1.le,hs.2⟩) (norm_nonneg _)))

theorem convolution_sum (hx : 0≤x) (ht : 0<t) :
    HasSum (fun n => correction m x v (n+1) t)
      (∫ s in (0:ℝ)..t,convolution (kick m x) (evolved m x v) t s) := by
  simp_rw [correction_succ m v x ht,intervalIntegral.integral_of_le ht.le]
  have hs := ((Real.summable_pow_div_factorial (t*x*m.K)).mul_right ‖v‖).mul_left ‖kick m x‖
  apply hasSum_integral_of_dominated_convergence
    (fun n _ => ‖kick m x‖*((t*x*m.K)^n/(n.factorial:ℝ)*‖v‖))
  · intro n
    exact (convolution_cont (A:=kick m x) ((correction_cont m v hx n).mono
      (show Ioc (0:ℝ) t ⊆ Ici 0 from fun _ h => h.1.le)) t).aestronglyMeasurable
        measurableSet_Ioc
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=t))]
      with s hs'
    exact convolution_majorant m v hx ht n hs'
  · exact .of_forall fun _ => hs
  · exact integrable_const _
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=t))]
    with s hs'
  exact ((correction_sum m v hx hs'.1.le).mapL (kick m x)).mapL (normalModeHeat (t-s))

structure Mild (A : NOp) (v : ModeSpace) (z : ℝ → ModeSpace) : Prop where
  cont : ∀ T,ContinuousOn z (Icc 0 T)
  value : ∀ t,0≤t → z t=normalModeHeat t v+∫ s in (0:ℝ)..t,convolution A z t s

theorem evolved_mild (hx : 0≤x) : Mild (kick m x) v (evolved m x v) := by
  refine ⟨evolved_cont m v hx,?_⟩
  intro t ht
  rcases ht.eq_or_lt with he|hp
  · subst t
    simp [evolved_start,heat_zero]
  rw [evolved,(correction_sum m v hx ht).summable.tsum_eq_zero_add,correction_zero,
    (convolution_sum m v hx hp).tsum_eq]

end UV.HorizontalField

end

/-! Uniqueness of the bounded-perturbation evolution and its composition
law. The iteration works on an arbitrary finite interval and makes
no smallness assumption on the horizontal spectral variable. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {A : NOp} {v : ModeSpace} {z w : ℝ → ModeSpace} {t r T : ℝ}

theorem Mild.int (h : Mild A v z) (ht : 0≤t) (r : ℝ) :
    IntervalIntegrable (convolution A z r) volume 0 t :=
  (convolution_cont (h.cont t) r).intervalIntegrable_of_Icc ht

theorem Mild.iterate (h : Mild A v z) (g : Mild A v w) {B : ℝ}
    (hb : ∀ t∈Icc 0 T,‖z t-w t‖≤B) (n : ℕ) :
    ∀ t∈Icc 0 T,‖z t-w t‖≤B*((‖A‖*t)^n/(n.factorial:ℝ)) := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    intro t ht
    let C := B*‖A‖^(n+1)/(n.factorial:ℝ)
    have hn (s : ℝ) (hs : s ∈ Ioc 0 t) :
        ‖convolution A z t s-convolution A w t s‖ ≤ C*s^n := by
      rw [convolution,convolution,←map_sub,←map_sub]
      refine (contraction _ _).trans (((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le,hs.2.trans ht.2⟩) (norm_nonneg _))).trans_eq ?_)
      dsimp only [C]
      rw [mul_pow,pow_succ]
      ring
    rw [h.value t ht.1,g.value t ht.1,add_sub_add_left_eq_sub,
      ←intervalIntegral.integral_sub (h.int ht.1 t) (g.int ht.1 t)]
    apply (intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall hn)
      ((show Continuous (fun s : ℝ => C*s^n) by fun_prop).intervalIntegrable _ _)).trans_eq
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,mul_pow]
    dsimp [C]
    field_simp

theorem Mild.unique (h : Mild A v z) (g : Mild A v w) (ht : 0≤t) : z t=w t := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (f:=fun s => ‖z s-w s‖) ((h.cont t).sub (g.cont t)).norm
  have hb (s : ℝ) (hs : s∈Icc 0 t) : ‖z s-w s‖≤B :=
    hB (mem_image_of_mem _ hs)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have hl := (Real.summable_pow_div_factorial (‖A‖*t)).tendsto_atTop_zero.const_mul B
  rw [mul_zero] at hl
  exact ge_of_tendsto' hl fun n => h.iterate g hb n t ⟨ht,le_rfl⟩

theorem Mild.restart (h : Mild A v z) (hr : 0≤r) :
    Mild A (z r) (fun t => z (t+r)) := by
  constructor
  · intro T
    exact (h.cont (T+r)).comp (by fun_prop : ContinuousOn (fun t => t+r) (Icc 0 T))
      (fun _ ht => ⟨add_nonneg ht.1 hr,by linarith [ht.2]⟩)
  intro t ht
  have hj : IntervalIntegrable (convolution A z (t+r)) volume r (t+r) :=
    ((convolution_cont (A:=A) (h.cont (t+r)) (t+r)).mono
      (Icc_subset_Icc hr le_rfl)).intervalIntegrable_of_Icc (le_add_of_nonneg_left ht)
  have h1 : (∫ s in (0:ℝ)..r,convolution A z (t+r) s) =
      normalModeHeat t (∫ s in (0:ℝ)..r,convolution A z r s) := by
    rw [←(normalModeHeat t).intervalIntegral_comp_comm (h.int hr r)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr] at hs
    simp only [convolution,add_sub_assoc,heat_add ht (sub_nonneg.mpr hs.2),
      ContinuousLinearMap.mul_apply]
  have h2 : (∫ s in (0:ℝ)..t,convolution A (fun u => z (u+r)) t s) =
      ∫ s in r..(t+r),convolution A z (t+r) s := by
    have he := intervalIntegral.integral_comp_add_right (a:=0) (b:=t)
      (convolution A z (t+r)) r
    rw [zero_add] at he
    rw [←he]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [convolution,add_sub_add_right_eq_sub]
  rw [h.value _ (add_nonneg ht hr),←intervalIntegral.integral_add_adjacent_intervals
    (h.int hr (t+r)) hj,h1,h2,h.value r hr,map_add,heat_add ht hr,
    ContinuousLinearMap.mul_apply,add_assoc]

theorem evolved_add (m : Medium) {x : ℝ} (hx : 0≤x) (v : ModeSpace)
    (ht : 0≤t) (hr : 0≤r) :
    evolved m x v (t+r)=evolved m x (evolved m x v r) t :=
  ((evolved_mild m v hx).restart hr).unique (evolved_mild m _ hx) ht

theorem fibre_zero (m : Medium) (x : ℝ) : fibre m x 0=1 := by
  have h : HasSum (fun n => poisson m.M 0 n x • ordered m.W n 0)
      (poisson m.M 0 0 x • ordered m.W 0 0) := by
    simpa using (finite_row (k:=0) (f:=fun n => poisson m.M 0 n x • ordered m.W n 0)
      fun n hn => by simp [poisson,zero_pow hn.ne'])
  simpa [fibre,poisson,ordered,heat_zero] using h.tsum_eq

theorem fibre_add (m : Medium) {x : ℝ} (hx : 0≤x) (ht : 0≤t) (hr : 0≤r) :
    fibre m x (t+r)=fibre m x t*fibre m x r := by
  rcases ht.eq_or_lt with h|ht
  · subst t;simp [fibre_zero]
  rcases hr.eq_or_lt with h|hr
  · subst r;simp [fibre_zero]
  apply ContinuousLinearMap.ext
  intro y
  rw [ContinuousLinearMap.mul_apply,fibre_evolved m y hx hr,
    (fibre m x t).map_smul_of_tower,fibre_evolved m _ hx ht,fibre_evolved m _ hx (add_pos ht hr),
    evolved_add m hx _ ht.le hr.le,←mul_smul,←exp_add]
  rw [show -((t+r)*m.M)*x= -(r*m.M)*x+ -(t*m.M)*x by ring]

end UV.HorizontalField

end

/-! Graph of the generator of the normal heat at zero. Membership is
equivalent to the complete mode equation with a square-summable image.
The converse rules out an implicit restriction to finite-mode vectors. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ExpandedRadialOperator
open private negative_identity_multiplier from UV.ExpandedRadialOperatorHeatConstruction

def normalGraph (v w : ModeSpace) : Prop :=
  ∀ i, w i=(modeRate i:ℂ)*v i

theorem mode_slope {v w : ModeSpace} (h : normalGraph v w) :
    Tendsto (fun t : ℝ => t⁻¹ • (normalModeHeat t v - v)) (𝓝[>] 0) (𝓝 (-w)) := by
  let a (t : ℝ) (i : ModeIndex) : ℂ := normalizedHeatSlope (modeRate i) t
  have ha (t : ℝ) (i : ModeIndex) : ‖a t i‖ ≤ 1 := by
    simpa only [a,Complex.norm_real,Real.norm_eq_abs] using normalizedHeatSlope_bound (modeRate_pos i) t
  have hl (i : ModeIndex) : Tendsto (fun t => a t i) (𝓝[>] (0:ℝ)) (𝓝 (-1 : ℂ)) := by
    have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (normalizedHeatSlope_tendsto (modeRate_pos i))
    simpa only [a,Function.comp_def,Complex.ofReal_neg,Complex.ofReal_one] using hi
  have hm := spectralMultiplier_tendsto modes a (fun _ => (-1:ℂ)) ha
    (fun _ => by norm_num) hl w
  rw [negative_identity_multiplier] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0<t at ht
  apply modes.repr.injective
  apply lp.ext
  funext i
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,map_sub,lp.coeFn_sub,Pi.sub_apply,spectralMultiplier_repr]
  change a t i*w i= (↑(t⁻¹):ℂ)*((normalModeHeat t v) i-v i)
  rw [h,normalModeHeat_entry ht.le]
  simp only [a,normalizedHeatSlope,if_pos ht,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_inv]
  field_simp [ht.ne',(modeRate_pos i).ne']

theorem mode_derivative (v w : ModeSpace) :
    HasDerivWithinAt (fun t => normalModeHeat t v) (-w) (Ioi 0) 0 ↔ normalGraph v w := by
  constructor
  · intro h i
    let P := (innerSL ℂ (modes i)).restrictScalars ℝ
    have he (u : ModeSpace) : P u=u i := by
      change ⟪modes i,u⟫_ℂ=u i
      rw [←modes.repr_apply_apply]
      rfl
    have hv : HasDerivWithinAt (fun t : ℝ => exp (-(t*modeRate i)) • v i)
        (-modeRate i • v i) (Ioi 0) 0 := by
      have he' : HasDerivAt (fun t : ℝ => exp (-(t*modeRate i))) (-modeRate i) 0 := by
        convert (((hasDerivAt_id (0:ℝ)).mul_const (modeRate i)).neg.exp) using 1
        simp
      exact (he'.smul_const _).hasDerivWithinAt
    have hh : HasDerivWithinAt (fun t : ℝ => P (normalModeHeat t v)) (-modeRate i • v i)
        (Ioi 0) 0 := by
      apply hv.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [he,normalModeHeat_entry (le_of_lt ht),Complex.real_smul]
      simp [he,heat_zero]
    have hp := P.hasFDerivAt.comp_hasDerivWithinAt 0 h
    have hd := tendsto_nhds_unique
      ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp hp)
      ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp hh)
    change P (-w)=_ at hd
    rw [map_neg,he,neg_smul,neg_inj,Complex.real_smul] at hd
    exact hd
  intro h
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply (mode_slope h).congr'
  filter_upwards [] with t
  rw [slope_def_module,sub_zero,heat_zero,ContinuousLinearMap.one_apply]

end UV.HorizontalField

end

/-! Identification of the generator on its full domain. The derivative of
the Duhamel correction at zero uses strong continuity, so no uniform
continuity of the unbounded free generator is assumed. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {v : ModeSpace} {z : ℝ → ModeSpace} {A : NOp}

def averageKick (A : NOp) (z : ℝ → ModeSpace) (t : ℝ) :=
  ∫ u,convolution A z t (t*u) ∂unitTime

theorem Mild.start (h : Mild A v z) : z 0=v := by
  simpa [heat_zero] using h.value 0 le_rfl

theorem Mild.average_start (h : Mild A v z) : averageKick A z 0=A v := by
  simp [averageKick,unitTime,convolution,h.start,heat_zero,Measure.real,
    Real.volume_Ioo]

theorem Mild.average_cont (h : Mild A v z) :
    ContinuousOn (averageKick A z) (Icc 0 1) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (f:=fun t => ‖A (z t)‖) (A.continuous.comp_continuousOn (h.cont 1)).norm
  have unit {t u : ℝ} (ht : t∈Icc (0:ℝ) 1) (hu : u∈Ioo (0:ℝ) 1) :
      t*u∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ht.1 hu.1.le,(mul_le_of_le_one_right ht.1 hu.2.le).trans ht.2⟩
  refine continuousOn_of_dominated ?_ ?_ (integrable_const B (μ:=unitTime)) ?_
  · intro t ht
    have hc : ContinuousOn (fun u => convolution A z t (t*u)) (Ioo (0:ℝ) 1) :=
      (convolution_cont (A:=A) (h.cont 1) t).comp
        (by fun_prop : ContinuousOn (fun u : ℝ => t*u) (Ioo 0 1)) (fun _ hu => unit ht hu)
    exact hc.aestronglyMeasurable measurableSet_Ioo
  · intro t ht
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))]
      with u hu
    exact (contraction _ _).trans (hB (mem_image_of_mem _ (unit ht hu)))
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))]
    with u hu
  have hc := (h.cont 1).comp (by fun_prop : ContinuousOn (fun t : ℝ => t*u) (Icc 0 1))
    (fun _ ht => unit ht hu)
  unfold convolution
  exact heat_apply_cont (τ:=fun t => t-t*u) (z:=fun t => A (z (t*u)))
    (by fun_prop) (A.continuous.comp_continuousOn hc)

theorem Mild.derivative (h : Mild A v z) :
    HasDerivWithinAt (fun t => z t-normalModeHeat t v) (A v) (Ioi 0) 0 := by
  have hl : Tendsto (averageKick A z) (𝓝[>] 0) (𝓝 (A v)) := by
    rw [←h.average_start]
    exact (h.average_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0<t := ht
  have he : t • averageKick A z t=∫ s in (0:ℝ)..t,convolution A z t s := by
    rw [averageKick,unitTime,setIntegral_congr_set Ioo_ae_eq_Ioc,
      ←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.smul_integral_comp_mul_left,
      mul_zero,mul_one]
  rw [slope_def_module,sub_zero,h.start,heat_zero,ContinuousLinearMap.one_apply,
    sub_self,sub_zero,h.value _ hp.le,add_sub_cancel_left,←he,inv_smul_smul₀ hp.ne']

variable (m : Medium) {x : ℝ}

def rate (m : Medium) : NOp := m.M • (1:NOp)-m.W

def fibreGraph (m : Medium) (x : ℝ) (v w : ModeSpace) : Prop :=
  normalGraph v (w - x • rate m v)

theorem fibre_generator (hx : 0≤x) (v w : ModeSpace) :
    HasDerivWithinAt (fun t => fibre m x t v) (-w) (Ioi 0) 0 ↔
      fibreGraph m x v w := by
  have h := (evolved_mild m v hx).derivative
  have hp : HasDerivAt (fun t : ℝ => exp (t*m.M*x)) (m.M*x) 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const m.M).mul_const x).exp using 1
    simp
  have hn : HasDerivAt (fun t : ℝ => exp (-(t*m.M)*x)) (-(m.M*x)) 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).mul_const m.M).neg).mul_const x).exp using 1
    simp
  have hea : kick m x v = x • m.W v := rfl
  have he : rate m v=m.M • v-m.W v := rfl
  unfold fibreGraph
  rw [←mode_derivative]
  constructor
  · intro hf
    have hg : HasDerivWithinAt (evolved m x v) (-w + (m.M*x) • v) (Ioi 0) 0 := by
      have hc := hp.hasDerivWithinAt.fun_smul hf
      simp only [zero_mul,exp_zero,one_smul,fibre_zero,ContinuousLinearMap.one_apply] at hc
      apply hc.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [fibre_evolved m v hx ht,←mul_smul,←exp_add,neg_mul,add_neg_cancel,exp_zero,one_smul]
      simp [evolved_start,fibre_zero]
    have hu := hg.sub h
    rw [hea] at hu
    have hv : -w + (m.M*x) • v-x • m.W v= -(w-x • rate m v) := by
      rw [he,smul_sub,smul_smul,mul_comm x m.M]
      abel
    rw [hv] at hu
    simpa only [Pi.sub_def,sub_sub_cancel] using hu
  intro hf
  have hg := hf.add h
  have hu : -(w-x • rate m v)+kick m x v= -w+(m.M*x) • v := by
    rw [hea,he,smul_sub,smul_smul,mul_comm x m.M]
    abel
  rw [hu] at hg
  have hv : HasDerivWithinAt (evolved m x v) (-w+(m.M*x) • v) (Ioi 0) 0 := by
    simpa only [Pi.add_def,add_sub_cancel] using hg
  have hc := hn.hasDerivWithinAt.fun_smul hv
  simp only [zero_mul,neg_zero,exp_zero,one_smul,evolved_start,neg_smul,
    add_neg_cancel_right] at hc
  apply hc.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact fibre_evolved m v hx ht
  simp [fibre_zero,evolved_start]

end UV.HorizontalField

end

/-! Reassemble bounded operators on the radial fibres into a bounded
operator on the full angular sum. The indices of two distinct radial
bases need not be definitionally equal. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ExpandedNormalWord
abbrev Slot (j : ℤ) := canonicalNormalWordSpectra.index j
abbrev Row (j : ℤ) := ℓ²(Slot j,ℂ)
abbrev FamilyOp := (j : ℤ) → Row j →L[ℂ] Row j

theorem square_sum {ι : Type} (u : ℓ²(ι,ℂ)) :
    HasSum (fun i => ‖u i‖^2) (‖u‖^2) := by
  have hp : 0<(2:ℝ≥0∞).toReal := by norm_num
  have hs := ((lp.memℓp u).summable hp).hasSum
  rw [←lp.norm_rpow_eq_tsum hp] at hs
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs

theorem row_mass (v : ModeSpace) :
    (∀ j : ℤ,Summable (fun i : Slot j => ‖v ⟨j,i⟩‖^2)) ∧
      Summable (fun j : ℤ => ∑' i : Slot j,‖v ⟨j,i⟩‖^2) :=
  (summable_sigma_of_nonneg (f:=fun p : ModeIndex => ‖v p‖^2)
    (fun _ => sq_nonneg _)).mp (square_sum v).summable

def row (j : ℤ) (v : ModeSpace) : Row j :=
  ⟨fun i => v ⟨j,i⟩,by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (row_mass v).1 j⟩

theorem row_parseval (v : ModeSpace) : HasSum (fun j => ‖row j v‖^2) (‖v‖^2) :=
  (square_sum v).sigma (fun j => square_sum (row j v))

theorem row_add (j : ℤ) (v w : ModeSpace) : row j (v+w)=row j v+row j w := by
  apply lp.ext
  rfl

theorem row_smul (j : ℤ) (c : ℂ) (v : ModeSpace) : row j (c • v)=c • row j v := by
  apply lp.ext
  rfl

variable {K : ℝ} (T : FamilyOp) (hp : 0≤K) (h : ∀ j,‖T j‖≤K)

def unpack (T : FamilyOp) (v : ModeSpace) (p : ModeIndex) :=
  T p.1 (row p.1 v) p.2

theorem unpack_bound (_hp' : 0≤K) (h' : ∀ j,‖T j‖≤K) (v : ModeSpace) :
    Summable (fun p => ‖unpack T v p‖^2) ∧ (∑' p,‖unpack T v p‖^2) ≤ (K*‖v‖)^2 := by
  have hr (j : ℤ) : HasSum (fun i : Slot j => ‖unpack T v ⟨j,i⟩‖^2)
      (‖T j (row j v)‖^2) := square_sum (ι:=Slot j) (T j (row j v))
  have hb (j : ℤ) : ‖T j (row j v)‖^2 ≤ K^2*‖row j v‖^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((T j).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h' j) (norm_nonneg _))) 2
  have hs := (row_parseval v).mul_left (K^2)
  have hx := hs.summable.of_nonneg_of_le (fun j => sq_nonneg _) hb
  have hd : Summable (fun p => ‖unpack T v p‖^2) :=
    (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun j => (hr j).summable,hx.congr fun j => (hr j).tsum_eq.symm⟩
  refine ⟨hd,?_⟩
  rw [←(hd.hasSum.sigma hr).tsum_eq,mul_pow]
  exact (hx.tsum_le_tsum hb hs.summable).trans_eq hs.tsum_eq

def angularMap (hp : 0≤K) (h : ∀ j,‖T j‖≤K) : ModeSpace →ₗ[ℂ] ModeSpace where
  toFun v := ⟨unpack T v,by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (unpack_bound T hp h v).1⟩
  map_add' v w := by
    apply lp.ext
    funext p
    change unpack T (v+w) p=unpack T v p+unpack T w p
    rw [unpack,row_add,map_add]
    rfl
  map_smul' c v := by
    apply lp.ext
    funext p
    change unpack T (c • v) p=c*unpack T v p
    rw [unpack,row_smul,map_smul]
    rfl

theorem angularMap_norm (v : ModeSpace) : ‖angularMap T hp h v‖≤K*‖v‖ := by
  apply lp.norm_le_of_tsum_le (by norm_num) (by positivity)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  exact (unpack_bound T hp h v).2

def angularOp (hp : 0≤K) (h : ∀ j,‖T j‖≤K) : NOp :=
  (angularMap T hp h).mkContinuous K (angularMap_norm T hp h)

theorem angularOp_norm : ‖angularOp T hp h‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_bound _ hp (angularMap_norm T hp h)

theorem angularOp_row (j : ℤ) (v : ModeSpace) :
    row j (angularOp T hp h v)=T j (row j v) := by
  apply lp.ext
  rfl

end UV.HorizontalField

end

/-! Multiplication by a bounded positive radial rate in the actual
complex radial Green bases. Bounds hold almost everywhere on the radial
measure. The measure-zero endpoints require no assigned values. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ExpandedNormalWord UV.ExpandedRadialOperator UV.ContinueCollarHSIdentity

structure RadialRate where
  κ : ℝ → ℝ
  lo : ℝ
  hi : ℝ
  positive : 0<lo
  ordered : lo≤hi
  measurable : AEStronglyMeasurable κ radialMeasure
  bounds : ∀ᵐ r ∂radialMeasure,κ r∈Icc lo hi

def defect (d : RadialRate) (r : ℝ) : ℂ := ↑(d.hi-d.κ r)

variable (d : RadialRate)

theorem defect_bound : ∀ᵐ r ∂radialMeasure,‖defect d r‖ ≤ d.hi-d.lo := by
  filter_upwards [d.bounds] with r hr
  rw [defect,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hr.2)]
  exact sub_le_sub_left hr.1 _

theorem defect_lp (f : ComplexRadialL2) :
    MemLp (fun r => defect d r*f r) 2 radialMeasure := by
  have hm : AEStronglyMeasurable (defect d) radialMeasure :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub d.measurable)
  exact (Lp.memLp f).mul' (memLp_top_of_bound hm _ (defect_bound d))

def radialLinear : ComplexRadialL2 →ₗ[ℂ] ComplexRadialL2 where
  toFun f := (defect_lp d f).toLp _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(defect_lp d (a+b)).coeFn_toLp,Lp.coeFn_add a b,
      Lp.coeFn_add ((defect_lp d a).toLp _) ((defect_lp d b).toLp _),
      (defect_lp d a).coeFn_toLp,(defect_lp d b).coeFn_toLp] with r h1 h2 h3 h4 h5
    rw [h1,h2,h3,Pi.add_apply,Pi.add_apply,h4,h5,mul_add]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [(defect_lp d (c • a)).coeFn_toLp,Lp.coeFn_smul c a,
      Lp.coeFn_smul c ((defect_lp d a).toLp _),(defect_lp d a).coeFn_toLp] with r h1 h2 h3 h4
    rw [RingHom.id_apply,h1,h2,h3,Pi.smul_apply,Pi.smul_apply,h4,smul_eq_mul,smul_eq_mul]
    ring

theorem radial_norm (f : ComplexRadialL2) :
    ‖radialLinear d f‖≤(d.hi-d.lo)*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(defect_lp d f).coeFn_toLp,defect_bound d] with r h1 h2
  rw [show radialLinear d f r=defect d r*f r from h1,norm_mul]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

def radialDefect : ComplexRadialL2 →L[ℂ] ComplexRadialL2 :=
  (radialLinear d).mkContinuous (d.hi-d.lo) (radial_norm d)

def basisAt (j : ℤ) : HilbertBasis (Slot j) ℂ ComplexRadialL2 :=
  complexRadialBasis (canonicalNormalWordSpectra.data j).basis

def conjugated : FamilyOp := fun j =>
  (basisAt j).repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((radialDefect d).comp (basisAt j).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugated_bound (j : ℤ) : ‖conjugated d j‖≤d.hi-d.lo := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr d.ordered)
  intro v
  change ‖(basisAt j).repr (radialDefect d ((basisAt j).repr.symm v))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (radial_norm d _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

def physical (d : RadialRate) : Medium where
  M := d.hi
  K := d.hi-d.lo
  D := d.hi-d.lo/2
  W := angularOp (conjugated d) (sub_nonneg.mpr d.ordered) (conjugated_bound d)
  norm_le := angularOp_norm _ _ _
  margin := by linarith [d.positive]
  decay := by linarith [d.positive]

def radialRow (j : ℤ) (v : ModeSpace) : ComplexRadialL2 :=
  (basisAt j).repr.symm (row j v)

theorem physical_defect (j : ℤ) (v : ModeSpace) :
    radialRow j ((physical d).W v)=radialDefect d (radialRow j v) := by
  change (basisAt j).repr.symm (row j (angularOp (conjugated d)
    (sub_nonneg.mpr d.ordered) (conjugated_bound d) v))=_
  rw [angularOp_row]
  exact (basisAt j).repr.symm_apply_apply _

end UV.HorizontalField

end

/-! Variable-rate horizontal magnetic comparison on the periodic scalar
normal surface. The same fibre semigroup gives the uncontracted operator
coefficient, prepared response and unweighted trace. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ExpandedRadialOperator UV.ContinueCollarHSIdentity

variable (d : RadialRate) {x t : ℝ}

theorem radialRow_sub (j : ℤ) (v w : ModeSpace) :
    radialRow j (v-w)=radialRow j v-radialRow j w := by
  have h : row j (v-w)=row j v-row j w := by apply lp.ext;rfl
  rw [radialRow,h,map_sub]
  rfl

theorem radialRow_scale (j : ℤ) (a : ℝ) (v : ModeSpace) :
    radialRow j (a • v)=a • radialRow j v := by
  rw [←Complex.coe_smul,←Complex.coe_smul,radialRow,row_smul,map_smul]
  rfl

theorem physical_rate (j : ℤ) (v : ModeSpace) :
    ∀ᵐ r ∂radialMeasure,radialRow j (rate (physical d) v) r=
      (d.κ r:ℂ)*radialRow j v r := by
  change ∀ᵐ r ∂radialMeasure,radialRow j (d.hi • v-(physical d).W v) r=_
  rw [radialRow_sub,radialRow_scale,physical_defect]
  let u := radialRow j v
  filter_upwards [Lp.coeFn_sub (d.hi • u) (radialDefect d u),Lp.coeFn_smul d.hi u,
    (defect_lp d u).coeFn_toLp] with r h1 h2 h3
  change (d.hi • u-radialDefect d u) r= (d.κ r:ℂ)*u r
  rw [h1,Pi.sub_apply,h2,Pi.smul_apply,Complex.real_smul,
    show radialDefect d u r=defect d r*u r from h3,defect,Complex.ofReal_sub]
  ring

theorem fibre_strong (m : Medium) (hx : 0≤x) (v : ModeSpace) (T : ℝ) :
    ContinuousOn (fun t => fibre m x t v) (Icc 0 T) := by
  refine ((show ContinuousOn (fun t : ℝ => exp (-(t*m.M)*x)) (Icc 0 T)
    by fun_prop).smul (evolved_cont m v hx T)).congr ?_
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simp [fibre_zero,evolved_start]
  exact fibre_evolved m v hx h

theorem physical_evolution (hx : 0≤x) :
    fibre (physical d) x 0=1 ∧
    (∀ s t : ℝ,0≤s → 0≤t →
      fibre (physical d) x (s+t)=fibre (physical d) x s*fibre (physical d) x t) ∧
    (∀ v T,ContinuousOn (fun t => fibre (physical d) x t v) (Icc 0 T)) ∧
    (∀ t : ℝ,0<t → ‖fibre (physical d) x t‖≤1) ∧
    (∀ v w : ModeSpace,
      HasDerivWithinAt (fun t => fibre (physical d) x t v) (-w) (Ioi 0) 0 ↔
        normalGraph v (w-x • rate (physical d) v)) := by
  refine ⟨fibre_zero _ _,fun _ _ hs ht => fibre_add _ hx hs ht,fibre_strong _ hx,?_,fibre_generator _ hx⟩
  intro t ht
  exact (fibre_est _ ht hx).trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (mul_nonneg ht.le (sub_nonneg.mpr (physical d).decay.le))) hx))

theorem physical_quadratic (ht : 0<t) :
    Tendsto (fun b => (b^2)⁻¹ • lossOp (physical d) b t)
      (𝓝[≠] 0) (𝓝 (scalarMagneticQuadratic • normalModeHeat t)) :=
  horizontal_quadratic _ ht

theorem physical_prepared {ι : Type*} [Countable ι] {p : ι → ℝ}
    (hs : Summable p) (hp : ∀ i,0≤p i) (hn : ∃ i,0<p i)
    {v : ι → ModeSpace} (hv : ∀ i, ‖v i‖=1) {T : ℝ} (hT : 0<T) :
    (∀ t : ℝ, 0<t → Tendsto (fun b => prepared p v (lossOp (physical d) b t)/b^2)
      (𝓝[≠] 0) (𝓝 (scalarMagneticQuadratic * prepared p v (normalModeHeat t)))) ∧
    ¬ IntegrableOn (fun t => scalarMagneticQuadratic*prepared p v (normalModeHeat t)/t)
        (Ioc 0 T) ∧
    ∀ η : ℝ,0<η → ∃ δ : ℝ,0<δ ∧ ∀ x y : ℝ,0<x → x≤y → y<δ →
      |(∫ t in Ioc x y,scalarMagneticQuadratic * prepared p v (normalModeHeat t)/t) -
        scalarMagneticQuadratic * (∑' i,p i) * log (y/x)| ≤ η*log (y/x) := by
  have h := prepared_coefficient (physical d) hs hp hn hv hT
  exact ⟨h.1,h.2,fun _ he => normalMode_log_estimate hs hv he⟩

theorem physical_trace (b : ℝ) :
    (∀ t : ℝ, 0<t → Summable (fun i => ‖entry (lossOp (physical d) b t) i‖)) ∧
    Tendsto (fun t : ℝ => t • tr (lossOp (physical d) b t)) (𝓝[>] 0)
      (𝓝 ((b^2/(60*(4*π)^2):ℝ):ℂ)) :=
  ⟨fun _ ht => (horizontal_trace _ ht b).1,full_short_time _ b⟩

theorem physical_coefficients (ht : 0<t) :
    (∀ᶠ b : ℝ in 𝓝 0,HasSum (fun k => b^(k+2) • traceCoefficient (physical d) k t)
      (tr (lossOp (physical d) b t))) ∧
    (∀ k : ℕ, Odd k → traceCoefficient (physical d) k t=0) ∧
    (∀ k : ℕ,2≤k → IntegrableOn (fun s => s⁻¹ • traceCoefficient (physical d) k s)
        (Ioo 0 1)) := by
  refine ⟨?_,fun k hk => by simp [traceCoefficient,analyticLoss.even k hk],
    fun k hk => higher_integrable _ k hk⟩
  let m := physical d
  have hc : Continuous (fun b : ℝ => |b*(t*(m.M+m.D))|) := by fun_prop
  filter_upwards [(hc.tendsto 0).eventually
    (gt_mem_nhds (by simpa using analyticLoss.pos))] with b hb
  exact horizontal_series m ht hb

end UV.HorizontalField

end

/-! Uniqueness among strongly continuous contraction semigroups with
the specified generator. A right derivative suffices. In particular
the argument does not require operator-norm continuity at time zero. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


/-- Time evolution on the closed positive time axis. -/
structure Flow (U : ℝ → NOp) : Prop where
  initial : U 0=1
  step : ∀ s t,0≤s → 0≤t → U (s+t)=U s*U t
  strong : ∀ v T,ContinuousOn (fun t => U t v) (Icc 0 T)
  bound : ∀ t,0<t → ‖U t‖≤1

variable {U V : ℝ → NOp} {v w : ModeSpace} {s T : ℝ}

theorem Flow.contraction (h : Flow U) (hs : 0≤s) (v : ModeSpace) :
    ‖U s v‖≤‖v‖ := by
  rcases hs.eq_or_lt with h0|hp
  · subst s;simp [h.initial]
  exact ((U s).le_opNorm v).trans ((mul_le_mul_of_nonneg_right (h.bound s hp)
    (norm_nonneg v)).trans_eq (one_mul _))

theorem Flow.slope (h : Flow U) :
    HasDerivWithinAt (fun t => U t v) (-w) (Ioi 0) 0 ↔
      Tendsto (fun t : ℝ => t⁻¹ • (U t v - v)) (𝓝[>] 0) (𝓝 (-w)) := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have he : _root_.slope (fun t => U t v) 0 = fun t : ℝ => t⁻¹ • (U t v-v) := by
    funext t
    rw [slope_def_module,sub_zero,h.initial,ContinuousLinearMap.one_apply]
  rw [he]

theorem Flow.transport (h : Flow U) (hs : 0≤s)
    (hv : HasDerivWithinAt (fun t => U t v) (-w) (Ioi 0) 0) :
    HasDerivWithinAt (fun t => U t (U s v)) (-(U s w)) (Ioi 0) 0 := by
  have hl := ((U s).continuous.tendsto _).comp (h.slope.mp hv)
  rw [map_neg] at hl
  rw [h.slope]
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply,(U s).map_smul_of_tower,map_sub,
    ←ContinuousLinearMap.mul_apply,←h.step s t hs (le_of_lt ht),add_comm,
    h.step t s (le_of_lt ht) hs,ContinuousLinearMap.mul_apply]

def meeting (U V : ℝ → NOp) (v : ModeSpace) (T s : ℝ) :=
  U (T-s) (V s v)

theorem Flow.meeting_cont (h : Flow U) (g : Flow V) (v : ModeSpace) (T : ℝ) :
    ContinuousOn (meeting U V v T) (Icc 0 T) := by
  intro s hs
  have hu : ContinuousOn (fun y => U (T-y) (V s v)) (Icc 0 T) :=
    (h.strong (V s v) T).comp (by fun_prop : ContinuousOn (fun y => T-y) (Icc 0 T))
      (fun _ hy => ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩)
  have ha := tendsto_iff_dist_tendsto_zero.mp (g.strong v T s hs).tendsto
  have hb := tendsto_iff_dist_tendsto_zero.mp (hu s hs).tendsto
  have hc := ha.add hb
  rw [zero_add] at hc
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hc
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply (dist_triangle _ (U (T-y) (V s v)) _).trans
  refine add_le_add ?_ le_rfl
  rw [meeting,dist_eq_norm,dist_eq_norm,←map_sub]
  exact h.contraction (sub_nonneg.mpr hy.2) _

theorem Flow.meeting_right (h : Flow U) (g : Flow V) (hs : s∈Ico 0 T)
    (hu : HasDerivWithinAt (fun t => U t (V s v)) (-w) (Ioi 0) 0)
    (hv : HasDerivWithinAt (fun t => V t (V s v)) (-w) (Ioi 0) 0) :
    HasDerivWithinAt (meeting U V v T) 0 (Ici s) s := by
  have hz := (g.slope.mp hv).sub (h.slope.mp hu)
  rw [sub_self] at hz
  have ht : Tendsto (fun y => y-s) (𝓝[>] s) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc := (show Continuous (fun y : ℝ => y-s) by fun_prop).tendsto s
    rw [sub_self] at hc
    refine ⟨hc.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact sub_pos.mpr (show s<y from hy)
  apply HasDerivWithinAt.Ici_of_Ioi
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have hh := (hz.comp ht).norm
  rw [norm_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [Ioo_mem_nhdsGT hs.2] with y hy
  have hy' := sub_nonneg.mpr hy.1.le
  have hx := sub_nonneg.mpr hy.2.le
  have he : meeting U V v T y-meeting U V v T s =
      U (T-y) (V (y-s) (V s v)-U (y-s) (V s v)) := by
    have hv' : V (y-s) (V s v)=V y v := by
      rw [←ContinuousLinearMap.mul_apply,←g.step _ _ hy' hs.1,sub_add_cancel]
    have hu' : U (T-y) (U (y-s) (V s v))=U (T-s) (V s v) := by
      rw [←ContinuousLinearMap.mul_apply,←h.step _ _ hx hy',sub_add_sub_cancel]
    rw [meeting,meeting,map_sub,hv',hu']
  simp only [Function.comp_apply,slope_def_module,he,←(U (T-y)).map_smul_of_tower,
    ←smul_sub,sub_sub_sub_cancel_right]
  exact h.contraction hx _

end UV.HorizontalField

end

/-! There is no freedom in the horizontal fibre evolution. Agreement of
the infinitesimal action on the stated normal graph suffices. The
comparison uses the dense family of individual normal eigenmodes. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {U V : ℝ → NOp} {T x : ℝ} (d : RadialRate)

theorem Flow.unique_vector (h : Flow U) (g : Flow V) (hT : 0≤T)
    (incl : ∀ v w : ModeSpace,HasDerivWithinAt (fun t => V t v) (-w) (Ioi 0) 0 →
      HasDerivWithinAt (fun t => U t v) (-w) (Ioi 0) 0)
    {v w : ModeSpace} (hv : HasDerivWithinAt (fun t => V t v) (-w) (Ioi 0) 0) :
    U T v=V T v := by
  have hr (s : ℝ) (hs : s∈Ico 0 T) :
      HasDerivWithinAt (meeting U V v T) 0 (Ici s) s := by
    have hd := g.transport hs.1 hv
    exact h.meeting_right g hs (incl _ _ hd) hd
  have hc := constant_of_has_deriv_right_zero (h.meeting_cont g v T) hr T ⟨hT,le_rfl⟩
  simpa only [meeting,sub_self,h.initial,g.initial,sub_zero,
    ContinuousLinearMap.one_apply] using hc.symm

theorem mode_graph (i : ModeIndex) :
    normalGraph (modes i) ((modeRate i:ℂ) • modes i) := by
  classical
  intro j
  change (modeRate i:ℂ) * modes i j=(modeRate j:ℂ) * modes i j
  by_cases h : j=i
  · subst j;rfl
  have he : modes i j=0 := by
    change modes.repr (modes i) j=0
    rw [modes.repr_self,lp.single_apply,Pi.single_apply,if_neg h]
  rw [he,mul_zero,mul_zero]

theorem physical_unique (hx : 0≤x) (hT : 0≤T) (hu : Flow U)
    (ha : ∀ v w : ModeSpace, normalGraph v (w-x • rate (physical d) v) →
      HasDerivWithinAt (fun t => U t v) (-w) (Ioi 0) 0) :
    U T=fibre (physical d) x T := by
  obtain ⟨hi,hs,hc,hb,hg⟩ := physical_evolution d hx
  have h : Flow (fibre (physical d) x) := ⟨hi,hs,hc,hb⟩
  have he (i : ModeIndex) : U T (modes i)=fibre (physical d) x T (modes i) := by
    apply hu.unique_vector h hT (fun v w hv => ha v w ((hg v w).mp hv))
      (w:=(modeRate i:ℂ) • modes i + x • rate (physical d) (modes i))
    rw [hg,add_sub_cancel_right]
    exact mode_graph i
  apply ContinuousLinearMap.ext
  intro v
  apply ((U T).hasSum (modes.hasSum_repr v)).unique
  apply ((fibre (physical d) x T).hasSum (modes.hasSum_repr v)).congr_fun
  intro i
  simp only [map_smul,he]

/-- Existence, the full generator graph and uniqueness, on every
nonnegative squared horizontal momentum, with no smallness condition. -/
theorem physical_identification (hx : 0≤x) :
    ∃ V : ℝ → NOp, Flow V ∧
      (∀ v w : ModeSpace,HasDerivWithinAt (fun t => V t v) (-w) (Ioi 0) 0 ↔
        normalGraph v (w-x • rate (physical d) v)) ∧
      (∀ U,Flow U → (∀ v w : ModeSpace,normalGraph v (w-x • rate (physical d) v) →
        HasDerivWithinAt (fun t => U t v) (-w) (Ioi 0) 0) → EqOn U V (Ici 0)) ∧
      V=fibre (physical d) x := by
  obtain ⟨hi,hs,hc,hb,hg⟩ := physical_evolution d hx
  exact ⟨_,⟨hi,hs,hc,hb⟩,hg,fun _ hu ha _ ht => physical_unique d hx ht hu ha,rfl⟩

end UV.HorizontalField

end

/-! The preparation is an arbitrary nonzero positive nuclear operator
on the actual normal space. The diagonal is used only after extracting
the operator coefficient. Commutation of the state with the heat or
with the diffusion rate is never assumed. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ThermalPair.Duhamel (NuclearCost)
variable {J : Type*} {C : ℝ} {ρ : NOp}

def weight (ρ : NOp) (i : ModeIndex) := (entry ρ i).re

theorem weight_sum (hρ : NuclearCost J ρ C) : Summable (weight ρ) :=
  (Complex.reCLM.hasSum (hρ.diagonal modes).1.of_norm.hasSum).summable

theorem weight_nn (hp : ρ.IsPositive) (i : ModeIndex) : 0≤weight ρ i :=
  hp.re_inner_nonneg_right _

theorem weight_real (hp : ρ.IsPositive) (i : ModeIndex) : (weight ρ i : ℂ)=entry ρ i := by
  unfold weight
  apply Complex.conj_eq_iff_re.mp
  rw [entry,inner_conj_symm,hp.inner_left_eq_inner_right]

theorem null_vector (hp : ρ.IsPositive) (v : ModeSpace) (h : (⟪v,ρ v⟫_ℂ).re=0) :
    ρ v=0 := by
  by_contra hv
  have h0 := norm_pos_iff.mpr hv
  have he : ⟪v,ρ (ρ v)⟫_ℂ=⟪ρ v,ρ v⟫_ℂ :=
    (hp.toLinearMap.isSymmetric v (ρ v)).symm
  let a := (⟪ρ v,ρ (ρ v)⟫_ℂ).re
  let t := -(a+1)/(2*‖ρ v‖^2)
  have ht : a+2*t*‖ρ v‖^2= -1 := by
    unfold t
    field_simp
    ring
  have hx : 0≤(⟪ρ v+t • v,ρ (ρ v+t • v)⟫_ℂ).re :=
    hp.re_inner_nonneg_right _
  rw [map_add,ρ.map_smul_of_tower] at hx
  simp only [inner_add_left,inner_add_right,
    ←Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hx
  simp only [he,inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow,Complex.add_re,
    Complex.re_ofReal_mul,Complex.ofReal_re,h] at hx
  dsimp only [a] at ht
  linarith

theorem weight_nonzero (hp : ρ.IsPositive) (hn : ρ≠0) : ∃ i,0<weight ρ i := by
  by_contra! hz
  have h (i : ModeIndex) : ρ (modes i)=0 :=
    null_vector hp _ (le_antisymm (hz i) (weight_nn hp i))
  apply hn
  apply ContinuousLinearMap.ext
  intro x
  have he := ρ.hasSum (modes.hasSum_repr x)
  simp only [map_smul,h,smul_zero] at he
  exact he.unique hasSum_zero

theorem state_cost (hρ : NuclearCost J ρ C) (A : NOp) :
    dominates (ρ*A) (‖(1:NOp)‖*C*‖A‖) := by
  have h := (hρ.sandwich 1 A).diagonal modes
  rwa [one_mul] at h

def pairLinear (hρ : NuclearCost J ρ C) : NOp →ₗ[ℂ] ℂ where
  toFun A := tr (ρ*A)
  map_add' A B := by
    rw [mul_add,tr,tr,tr,←Summable.tsum_add
      (f:=entry (ρ*A)) (g:=entry (ρ*B))
      (state_cost hρ A).1.of_norm (state_cost hρ B).1.of_norm]
    apply tsum_congr
    intro i
    simp only [entry,ContinuousLinearMap.add_apply,inner_add_right]
  map_smul' c A := by
    rw [RingHom.id_apply,tr,tr,smul_eq_mul,←tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [entry,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
      map_smul,inner_smul_right]

def pairOp (hρ : NuclearCost J ρ C) : NOp →L[ℂ] ℂ :=
  (pairLinear hρ).mkContinuous (‖(1:NOp)‖*C) (fun A => (state_cost hρ A).trace_le)

theorem state_real_heat (hp : ρ.IsPositive) {t : ℝ} (ht : 0<t) :
    tr (ρ*normalModeHeat t)=(prepared (weight ρ) modes (normalModeHeat t):ℂ) := by
  rw [tr,prepared,Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  rw [Complex.ofReal_mul,weight_real hp,entry,entry,ContinuousLinearMap.mul_apply,
    heat_on_mode ht,map_smul,inner_smul_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    modes.orthonormal.norm_eq_one]
  simp [mul_comm]

theorem state_trace (hp : ρ.IsPositive) :
    tr ρ=((∑' i,weight ρ i : ℝ):ℂ) := by
  rw [tr,Complex.ofReal_tsum]
  exact tsum_congr fun i => (weight_real hp i).symm

end UV.HorizontalField

end

/-! Operator trace of the preparation times the magnetic loss.
The limit is complex and the coefficient itself is real. The error
bound compares any two sufficiently short proper times. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ThermalPair.Duhamel (NuclearCost)
variable {J : Type*} {C : ℝ} {ρ : NOp}

theorem state_quadratic (d : RadialRate) (hρ : NuclearCost J ρ C)
    (hp : ρ.IsPositive) {t : ℝ} (ht : 0<t) :
    Tendsto (fun b : ℝ => (b^2)⁻¹ • tr (ρ*lossOp (physical d) b t)) (𝓝[≠] 0)
      (𝓝 ((scalarMagneticQuadratic * prepared (weight ρ) modes (normalModeHeat t) : ℝ):ℂ)) := by
  have h := ((pairOp hρ).continuous.tendsto _).comp (physical_quadratic d ht)
  have he (A : NOp) : pairOp hρ A=tr (ρ*A) := rfl
  simp only [Function.comp_def,(pairOp hρ).map_smul_of_tower,he,state_real_heat hp ht,
    Complex.real_smul] at h
  simpa only [Complex.real_smul,Complex.ofReal_mul] using h

theorem state_logarithm (hρ : NuclearCost J ρ C) (hp : ρ.IsPositive) (hn : ρ≠0)
    {T : ℝ} (hT : 0<T) :
    0 < (tr ρ).re ∧
    ¬ IntegrableOn (fun t => scalarMagneticQuadratic * prepared (weight ρ) modes
        (normalModeHeat t)/t) (Ioc 0 T) ∧
    ∀ η : ℝ,0<η → ∃ δ : ℝ,0<δ ∧ ∀ x y : ℝ,0<x → x≤y → y<δ →
      |(∫ t in Ioc x y,scalarMagneticQuadratic * prepared (weight ρ) modes
          (normalModeHeat t)/t) - scalarMagneticQuadratic * (tr ρ).re * log (y/x)| ≤
          η*log (y/x) := by
  letI := mode_countable
  have hs := weight_sum hρ
  have hx := weight_nonzero hp hn
  have hv := modes.orthonormal.norm_eq_one
  rw [state_trace hp,Complex.ofReal_re]
  refine ⟨?_,normalMode_divergence hs (weight_nn hp) hx hv hT,
    fun _ he => normalMode_log_estimate hs hv he⟩
  obtain ⟨i,hi⟩ := hx
  exact hi.trans_le (hs.le_tsum i (fun j _ => weight_nn hp j))

end UV.HorizontalField

end


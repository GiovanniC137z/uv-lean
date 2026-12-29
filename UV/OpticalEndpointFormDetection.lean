import UV.OpticalEndpointFormOpenChannel

/-! A locally bounded nonvanishing radial matrix element detects every nonzero scalar L² vector by compact radial tests. No pointwise smoothness of that Hilbert vector is assumed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band


def regularProbe (w:ℝ→ℂ):Prop:=Measurable w ∧
  ∀ K:Set ℝ,IsCompact K→K⊆interval→∃ A:ℝ,∀ r∈K,‖w r‖≤A

variable {w:ℝ→ℂ} (a:regularProbe w)

def realCore (f:ℝ→ℝ):=ContDiff ℝ ∞ f ∧ tsupport f⊆interval
def view (w:ℝ→ℂ) (f:ℝ→ℝ) (r:ℝ):=conj ((f r:ℂ)*w r)

include a
theorem view_mem {f:ℝ→ℝ} (u:realCore f):MemLp (view w f) 2 dr:=by
  have s:IsCompact (tsupport f):=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (u.2.trans Ioo_subset_Icc_self)
  obtain ⟨A,b⟩:=a.2 _ s u.2
  obtain ⟨B,c⟩:=s.exists_bound_of_continuousOn u.1.continuous.continuousOn
  have m:Measurable (view w f):=Complex.continuous_conj.measurable.comp
    (u.1.continuous.measurable.complex_ofReal.mul a.1)
  apply MemLp.of_bound m.aestronglyMeasurable (max 0 B*max 0 A)
  filter_upwards with r
  rw [view,Complex.norm_conj,norm_mul,Complex.norm_real]
  by_cases h:r∈tsupport f
  · exact mul_le_mul ((c r h).trans (le_max_right ..)) ((b r h).trans (le_max_right ..))
      (norm_nonneg _) (le_max_left ..)
  rw [Function.notMem_support.mp (fun k=>h (subset_closure k)),norm_zero,zero_mul]
  positivity

def viewer (a:regularProbe w) {f:ℝ→ℝ} (u:realCore f):Chart.Space ℂ:=(view_mem a u).toLp _

theorem detects (p:∀ r∈interval,w r≠0) (v:Chart.Space ℂ)
    (t:∀ f:ℝ→ℝ,∀ u:realCore f,⟪viewer a u,v⟫=0):v=0:=by
  have l:LocallyIntegrableOn (fun r=>w r*v r) interval dr:=by
    apply (locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed).mpr
    intro K h s
    obtain ⟨A,b⟩:=a.2 _ s h
    have k:MemLp w ⊤ (dr.restrict K):=MemLp.of_bound a.1.aestronglyMeasurable A
      ((ae_restrict_mem s.measurableSet).mono b)
    exact ((Lp.memLp v).integrable (by norm_num : 1≤(2:ℝ≥0∞))).integrableOn.mul_of_top_right k
  have e:∀ᵐ r ∂dr,r∈interval→w r*v r=0:=by
    refine (show IsOpen interval from isOpen_Ioo).ae_eq_zero_of_integral_contDiff_smul_eq_zero l ?_
    intro f hf _ sf
    have g:realCore f:=⟨hf,sf⟩
    refine Eq.trans ?_ (t f g)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(view_mem a g).coeFn_toLp] with r m
    rw [viewer,m,RCLike.inner_apply,view,starRingEnd_self_apply,Complex.real_smul]
    ring
  apply Lp.ext
  filter_upwards [radial_ae,e,Lp.coeFn_zero ℂ 2 dr] with r h g z
  rw [z];exact (mul_eq_zero.mp (g h)).resolve_left (p _ h)

end Lowest

end UV.WilsonForm

import UV.PhotonLimitHankel

/-! The full cone of bounded positive Hankel kernels is stable under forward differences and forward shifts. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral
variable {I:Type} [Fintype I]

def shift (F:ℝ→ℝ) (a:ℝ) (t:ℝ):=F (t+a)
def drop (F:ℝ→ℝ) (a:ℝ) (t:ℝ):=F t-F (t+a)

namespace Hankel
variable {F:ℝ→ℝ} (h:Hankel F) {a:ℝ} (l:0≤a)
include h l
theorem smaller (t w:I→ℝ) (p:∀ i,0≤t i):quad F t w a≤quad F t w 0:=by
  let D:=quad F t w '' Ici 0
  have b:BddAbove D:=by
    obtain ⟨C,u⟩:=h.bounded_quad t w p
    exact ⟨C,by rintro _ ⟨x,hx,rfl⟩;exact u x hx⟩
  have m (x:ℝ) (k:0≤x):quad F t w x≤sSup D:=le_csSup b ⟨x,k,rfl⟩
  have r:sSup D≤(quad F t w 0+sSup D)/2:=by
    refine csSup_le (s:=D) ⟨_,0,mem_Ici.mpr le_rfl,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    have u:=h.midpoint t w p 0 (2*x) le_rfl (by exact mul_nonneg (by norm_num) hx)
    rw [zero_add,mul_div_cancel_left₀ _ (by norm_num)] at u
    linarith [m (2*x) (mul_nonneg (by norm_num) hx)]
  exact (m a l).trans (by linarith)

theorem diff:Hankel (drop F a) where
  bounded:=by
    obtain ⟨M,b⟩:=h.bounded
    exact ⟨M+M,fun t p=>(abs_sub ..).trans (add_le_add (b t p) (b _ (add_nonneg p l)))⟩
  form:=by
    intro J _ t w p
    simpa only [quad,drop,add_zero,mul_sub,Finset.sum_sub_distrib] using
      sub_nonneg.mpr (h.smaller l t w p)

theorem advance:Hankel (shift F a) where
  bounded:=by
    obtain ⟨M,b⟩:=h.bounded
    exact ⟨M,fun t p=>b _ (add_nonneg p l)⟩
  form:=by
    intro J _ t w p
    apply (h.form (fun i=>t i+a/2) w (fun i=>by linarith [p i])).trans_eq
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
    unfold shift
    ring_nf

end Hankel
end Spectral
end UV.PhotonLimit

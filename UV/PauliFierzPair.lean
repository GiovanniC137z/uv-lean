import UV.PauliFierzCore

/-! The Hilbert product agrees with the actual configuration integral. A pointwise exponential majorant gives an explicit norm budget. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {N:ℕ} {a C:ℝ} {f g:Wave}

theorem Test.inner_int (u:Test f) (w:Test g) :
    Integrable (fun x=>g x*conj (f x)) fock := by
  refine (L2.integrable_inner (𝕜:=ℂ) (vec f) (vec g)).congr ?_
  filter_upwards [u.rep,w.rep] with x l r
  rw [RCLike.inner_apply,l,r]

theorem Test.ip (u:Test f) (w:Test g) :
    ⟪vec f,vec g⟫=(∫ x,g x*conj (f x) ∂fock) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [u.rep,w.rep] with x l r
  rw [RCLike.inner_apply,l,r]

theorem Test.sq_int (u:Test f) :
    Integrable (fun x=>‖f x‖^2) fock :=
  (memLp_two_iff_integrable_sq_norm u.1.aestronglyMeasurable).mp u.mem

theorem Test.square (u:Test f) :
    ‖vec f‖^2=(∫ x,‖f x‖^2 ∂fock) := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),u.ip u,←integral_re (u.inner_int u)]
  refine integral_congr_ae (.of_forall fun x=>?_)
  change (f x*conj (f x)).re=_
  rw [Complex.mul_conj,Complex.ofReal_re]
  exact (Complex.sq_norm _).symm

theorem Major.cost (u:Major N a C f) (h:0<a) (w:Test f) :
    ‖vec f‖^2≤C^2*budget N (a+a) := by
  rw [w.square,←(roof_int N (add_pos h h)).2,←integral_const_mul]
  exact integral_mono w.sq_int ((roof_int N (add_pos h h)).1.const_mul _) u.square

theorem Test.integrable (u:Test f) : Integrable f fock := by
  obtain ⟨m,_,N,a,C,h,u⟩:=u
  exact ((roof_int N h).1.const_mul C).mono' m.aestronglyMeasurable (.of_forall u.roof_le)

end UV.PauliFierz

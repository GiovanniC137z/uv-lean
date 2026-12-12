import UV.WilsonSmoothPairing

/-! The relative Berezin measure is evaluated on the raw owner spinors.
The only denominator is the free principal determinant, independent of
the source, the hopping strength and the electric coupling. -/
noncomputable section
namespace UV.WilsonCharge.Chart
open Matrix Finset MeasureTheory Filter UV.DiracArrow UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped ComplexConjugate Kronecker Topology
variable {m w : ℝ} {K : Type} [Fintype K] [DecidableEq K]
variable (mode : K→TorusMode) (L : Bare.Law) (y : PreparedSample)

omit [Fintype K] [DecidableEq K] in
def links (e : ℝ) (j : Fin 4) :=
  linkMatrix mode (Bare.meas L y j true) (wilsonAxisDisplacement j (Bare.h y j)) e

def insertions (m w g e : ℝ) :=
  (g:ℂ) • sampleSection mode m w (Bare.h y) (preparedPhase e L.Z y)

theorem section_factor (a : Bare.Good L y) (hm : 0<m) (hw : 0≤w) (g e : ℝ) :
    fullSection mode m w g (Bare.h y) (links mode L y e) =
      principalSection mode m w * (1 + insertions mode L y m w g e) := by
  have phase : preparedPhase e L.Z y = fun j b x => phaseMark 0 e (Bare.X L y j b x) :=
    funext fun j => funext fun b => funext (prepared_phase_readout e L.Z y j b)
  rw [insertions,phase,sample_section_mark mode m w (Bare.h y) (Bare.meas L y) a]
  exact (relative_section_factor mode (Bare.h y) (Bare.meas L y) a (Bare.rev L y) hm hw g e).symm

theorem substituted_action (a : Bare.Good L y) (hm : 0<m) (hw : 0≤w) (g e : ℝ) :
    gamma5RowSubstitution (action mode m w g (Bare.h y) (links mode L y e)) =
      quadraticAction (K×Fin 4)
        (swapBlock (principalSection mode m w * (1 + insertions mode L y m w g e))) := by
  rw [charged_action,section_factor mode L y a hm hw]

def weightAt (m w g e : ℝ) :=
  let U := links mode L y e
  let D := flatBlock mode m w g (Bare.h y) U
  let F := preparedPhase e L.Z y
  Complex.exp ((g:ℂ)*wilsonFirstWeight m w (Bare.h y) F - (insertions mode L y m w g e).trace) *
    ChargedDirichlet.finiteBerezin (ownerGamma5 K * swapBlock D) / (principalSection mode m w).det

theorem free_det_ne (hm : 0<m) (hw : 0≤w) : (principalSection mode m w).det ≠ 0 := by
  rw [principalSection,det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact Complex.ofReal_ne_zero.mpr (show 0<wilsonPrincipal m w (mode i.2) by
    unfold wilsonPrincipal; positivity).ne'

theorem induced_ratio (a : Bare.Good L y) (hm : 0<m) (hw : 0≤w) (g e : ℝ) :
    weightAt mode L y m w g e =
    Complex.exp ((g:ℂ)*wilsonFirstWeight m w (Bare.h y) (preparedPhase e L.Z y)) *
      regularizedDet (insertions mode L y m w g e) := by
  rw [weightAt,ChargedDirichlet.finite_berezin_eq_det,det_mul,owner_gamma5_det,one_mul,
    swapBlock,det_submatrix_equiv_self,flat_eq_section,section_factor mode L y a hm hw,det_mul,
    regularizedDet,sub_eq_add_neg,Complex.exp_add,div_eq_iff (free_det_ne mode hm hw)]
  ring

theorem cutoff_eq (a : Bare.Good L y) (hm : 0<m) (hw : 0≤w) (g e : ℝ) (s : Finset TorusMode) :
    weightAt (fun i : s => i.val) L y m w g e =
      sampleWeight s m w g (Bare.h y) (preparedPhase e L.Z y) :=
  induced_ratio _ L y a hm hw g e

theorem limit_weight (a : Bare.Good L y) {W : Bare.Weight} {S : Bare.Propagator}
    {hm : 0<m} {hw : 0≤w} (p : Bare.physical hm hw L W S) (e : ℝ) :
    Tendsto (fun s : Finset TorusMode => weightAt (fun i : s => i.val) L y m w 1 e)
      atTop (𝓝 (W e y:ℂ)) := by
  obtain ⟨_,hs,_,_,_,_,eq⟩ := p e y
  simp only [cutoff_eq L y a hm hw,eq]
  exact measured_fredholm_limit m w 1 (Bare.h y) (preparedPhase e L.Z y) hs

end UV.WilsonCharge.Chart

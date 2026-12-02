import UV.PoleCertificates

/-! The local reciprocal and finite pole matching in
`eq:local-Laurent-inverse`, `eq:finite-pole-matching`, and
`eq:general-tree-pole-matching`. The source supplies a nonzero Laurent
residue and a holomorphic regular part; no global invertibility or
physical-channel existence is inferred. -/

noncomputable section
open Filter
open scoped Topology

namespace UV

def localLaurentDenominator (p Z : ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  Z + (z - p) * h z

def localLaurentReciprocal (p Z : ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z - p) / localLaurentDenominator p Z h z

theorem localLaurentDenominator_nonzero_near {p Z : ℂ} {h : ℂ → ℂ}
    (hZ : Z ≠ 0) (hh : AnalyticAt ℂ h p) :
    ∀ᶠ z in 𝓝 p, localLaurentDenominator p Z h z ≠ 0 := by
  have hc : ContinuousAt (localLaurentDenominator p Z h) p :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hh.continuousAt)
  exact hc.eventually_ne (by simpa [localLaurentDenominator] using hZ)

/-- On the punctured neighborhood this is the genuine reciprocal of the
source's Laurent coefficient, not an assumed inverse relation. -/
theorem localLaurentReciprocal_eq_inverse {p Z z : ℂ} (h : ℂ → ℂ)
    (hz : z ≠ p) :
    localLaurentReciprocal p Z h z = (Z / (z - p) + h z)⁻¹ := by
  have hz0 : z - p ≠ 0 := sub_ne_zero.mpr hz
  have he : Z / (z - p) + h z = (Z + (z - p) * h z) / (z - p) := by
    field_simp
  rw [he, inv_div]
  rfl

theorem localLaurentReciprocal_zero (p Z : ℂ) (h : ℂ → ℂ) :
    localLaurentReciprocal p Z h p = 0 := by
  simp [localLaurentReciprocal]

theorem localLaurentReciprocal_analyticAt {p Z : ℂ} {h : ℂ → ℂ}
    (hZ : Z ≠ 0) (hh : AnalyticAt ℂ h p) :
    AnalyticAt ℂ (localLaurentReciprocal p Z h) p := by
  exact (analyticAt_id.sub analyticAt_const).div
    (analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hh))
    (by simpa [localLaurentDenominator] using hZ)

theorem localLaurentReciprocal_hasDerivAt {p Z : ℂ} {h : ℂ → ℂ}
    (hZ : Z ≠ 0) (hh : DifferentiableAt ℂ h p) :
    HasDerivAt (localLaurentReciprocal p Z h) Z⁻¹ p := by
  have hn : HasDerivAt (fun z : ℂ => z - p) 1 p :=
    (hasDerivAt_id p).sub_const p
  have hd : HasDerivAt (localLaurentDenominator p Z h) (h p) p := by
    convert (hasDerivAt_const p Z).add (hn.mul hh.hasDerivAt) using 1
    simp
  have hq := hn.div hd (by simpa [localLaurentDenominator] using hZ)
  convert hq using 1
  simp [localLaurentDenominator]
  field_simp

/-- All local reciprocal conclusions follow from the source Laurent data. -/
theorem local_laurent_inverse {p Z : ℂ} {h : ℂ → ℂ}
    (hZ : Z ≠ 0) (hh : AnalyticAt ℂ h p) :
    AnalyticAt ℂ (localLaurentReciprocal p Z h) p ∧
      localLaurentReciprocal p Z h p = 0 ∧
      HasDerivAt (localLaurentReciprocal p Z h) Z⁻¹ p ∧
      deriv (localLaurentReciprocal p Z h) p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, localLaurentDenominator p Z h z ≠ 0 := by
  have hd := localLaurentReciprocal_hasDerivAt hZ hh.differentiableAt
  exact ⟨localLaurentReciprocal_analyticAt hZ hh,
    localLaurentReciprocal_zero p Z h, hd, hd.deriv ▸ inv_ne_zero hZ,
    localLaurentDenominator_nonzero_near hZ hh⟩

/-- Correction relative to a declared full tree inverse K. -/
def localLaurentCorrection (p Z : ℂ) (h K : ℂ → ℂ) (z : ℂ) : ℂ :=
  K z - localLaurentReciprocal p Z h z

theorem localLaurentCorrection_analyticAt {p Z : ℂ} {h K : ℂ → ℂ}
    (hZ : Z ≠ 0) (hh : AnalyticAt ℂ h p) (hK : AnalyticAt ℂ K p) :
    AnalyticAt ℂ (localLaurentCorrection p Z h K) p :=
  hK.sub (localLaurentReciprocal_analyticAt hZ hh)

theorem localLaurentCorrection_hasDerivAt {p Z : ℂ} {h K : ℂ → ℂ}
    (hZ : Z ≠ 0) (hh : DifferentiableAt ℂ h p) (hK : DifferentiableAt ℂ K p) :
    HasDerivAt (localLaurentCorrection p Z h K) (deriv K p - Z⁻¹) p :=
  hK.hasDerivAt.sub (localLaurentReciprocal_hasDerivAt hZ hh)

/-- General source tree matching, obtained by differentiating the constructed
reciprocal. The correction is not assumed to be loop-only. -/
theorem local_laurent_tree_matching {p Z : ℂ} {h K : ℂ → ℂ}
    (hZ : Z ≠ 0) (hh : AnalyticAt ℂ h p) (hK : AnalyticAt ℂ K p) :
    K p - localLaurentCorrection p Z h K p = 0 ∧
      Z⁻¹ = deriv K p - deriv (localLaurentCorrection p Z h K) p := by
  constructor
  · simp [localLaurentCorrection, localLaurentReciprocal_zero]
  · rw [(localLaurentCorrection_hasDerivAt hZ hh.differentiableAt hK.differentiableAt).deriv]
    ring

/-- The reference inverse z-m0Squared gives the source finite Dyson
matching equations. m0Squared and p are independent sheet parameters. -/
theorem local_laurent_dyson_matching {p Z : ℂ} {h : ℂ → ℂ}
    (hZ : Z ≠ 0) (hh : AnalyticAt ℂ h p) (m0Squared : ℂ) :
    p - m0Squared - localLaurentCorrection p Z h (fun z => z - m0Squared) p = 0 ∧
      Z⁻¹ = 1 - deriv (localLaurentCorrection p Z h (fun z => z - m0Squared)) p := by
  have hmatch := local_laurent_tree_matching (K := fun z => z - m0Squared) hZ hh
    (analyticAt_id.sub analyticAt_const)
  have hd : deriv (fun z : ℂ => z - m0Squared) p = 1 :=
    ((hasDerivAt_id p).sub_const m0Squared).deriv
  simpa only [hd] using hmatch

end UV

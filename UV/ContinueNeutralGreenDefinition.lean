import Mathlib.Data.Real.Basic

/-! The literal neutral radial Green formula, shared by the operator and
coordinate developments without unrelated angular analysis imports. -/

noncomputable section
namespace UV.RoughCurvature

/-- The neutral inverse of -d²/dr²+2/r² has the regular left
solution r² and the right Dirichlet solution r⁻¹−r². -/
def neutralCollarGreen (r s : ℝ) : ℝ :=
  (min r s)^2*((max r s)⁻¹-(max r s)^2)/3

end UV.RoughCurvature

import UV.InducedDiracReadout

/-! The bare longitudinal projector and the transversely sampled
vertex, on a fixed Euclidean carrier. -/
noncomputable section
open Matrix Real
open scoped RealInnerProductSpace
namespace UV.SoftMass.Vertex

def coeff (q u : DiracMomentum) := ⟪q,u⟫ / ‖q‖^2
def along (q u : DiracMomentum) := coeff q u • q
def across (q u : DiracMomentum) := u - along q u
def attenuation (L : ℝ) (k q : DiracMomentum) := exp (-L*(‖k+q‖+‖k‖))
def current (L : ℝ) (k q u : DiracMomentum) :=
  along q u + attenuation L k q • across q u
def symbol (L : ℝ) (k q u : DiracMomentum) := diracSlash (current L k q u)
def parallelEntry (q : DiracMomentum) (a b : Fin 4) := q a*q b / ‖q‖^2
def transverseEntry (q : DiracMomentum) (a b : Fin 4) :=
  (if a=b then 1 else 0) - parallelEntry q a b

theorem along_axis (q : DiracMomentum) (a b : Fin 4) :
    along q (unitAxis b).val a = parallelEntry q a b := by
  have h : ⟪q,(unitAxis b).val⟫ = q b := by
    simp [unitAxis,PiLp.inner_apply,EuclideanSpace.single_apply]
  simp only [along,coeff,h,PiLp.smul_apply,smul_eq_mul,parallelEntry]
  ring

theorem projected (q u : DiracMomentum) : ⟪q,across q u⟫ = 0 := by
  by_cases h : q=0
  · simp [h]
  rw [across,inner_sub_right,along,real_inner_smul_right,real_inner_self_eq_norm_sq,
    coeff,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h)),sub_self]

theorem symbol_column (L : ℝ) (k q : DiracMomentum) (b : Fin 4) :
    symbol L k q (unitAxis b).val = ∑ a, ((parallelEntry q a b +
      exp (-L*(‖k+q‖+‖k‖))*transverseEntry q a b:ℝ):ℂ) • euclideanGamma a := by
  unfold symbol diracSlash
  refine Finset.sum_congr rfl ?_
  intro a _
  have h : (unitAxis b).val a = if a=b then 1 else 0 := by
    simp [unitAxis,EuclideanSpace.single_apply,eq_comm]
  simp only [current,PiLp.add_apply,along_axis,PiLp.smul_apply,smul_eq_mul,across,
    PiLp.sub_apply,attenuation,transverseEntry,h]

theorem contraction (L m : ℝ) (k q : DiracMomentum) (hq : q≠0) :
    Complex.I • symbol L k q q = freeDiracSymbol m (k+q) - freeDiracSymbol m k := by
  have h : along q q = q := by
    rw [along,coeff,real_inner_self_eq_norm_sq,div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hq)),one_smul]
  rw [symbol,current,across,h,sub_self,smul_zero,add_zero,freeDiracSymbol,freeDiracSymbol,
    diracSlash_add,smul_add]
  abel

theorem sum_columns (L : ℝ) (k q : DiracMomentum) :
    ∑ b, (q b:ℂ) • symbol L k q (unitAxis b).val = symbol L k q q := by
  have h : ∑ b, (q b:ℂ) • diracSlash (along q (unitAxis b).val) = diracSlash (along q q) := by
    have he (b : Fin 4) : ⟪q,(unitAxis b).val⟫ = q b := by
      simp [unitAxis,PiLp.inner_apply,EuclideanSpace.single_apply]
    have hq : ⟪q,q⟫ = ∑ b, q b * q b := by simp [PiLp.inner_apply]
    simp only [along,coeff,diracSlash_real_smul,he,smul_smul,←Finset.sum_smul,
      hq,Finset.sum_div,Complex.ofReal_sum]
    simp [mul_div_assoc]
  have hs (u v : DiracMomentum) : diracSlash (u-v) = diracSlash u - diracSlash v := by
    rw [eq_sub_iff_add_eq,←diracSlash_add,sub_add_cancel]
  simp only [symbol,current,across,diracSlash_add,diracSlash_real_smul,hs,smul_add,
    smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,h]
  simp_rw [smul_comm (_:ℂ) (attenuation L k q:ℂ), ←Finset.smul_sum,h]
  simp only [unitAxis,diracSlash_single]
  rfl

end UV.SoftMass.Vertex

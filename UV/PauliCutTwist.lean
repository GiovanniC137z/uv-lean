import UV.PauliCutDensity
import UV.PauliCutMass
import UV.PauliCutChiral

/-! Pair production at fixed timelike invariant S=4E². Here the scalar E is
the per-particle geo-momentum magnitude ω⋆ in natural units. The pseudoscalar
mass shift rotates the magnetic current. Its longitudinal singlet is
kept in the spin sum. The reference density vanishes past threshold. -/
noncomputable section
namespace UV.PauliCut
open Complex Real Set Filter
open scoped Matrix Topology ComplexConjugate

def twNorm (m v : ℝ) := Real.sqrt (m^2+v)

def twistedCut (m E v : ℝ) (f k : ℂ) : ℝ :=
  if m^2+v<E^2 then
    let M := twNorm m v
    let g := (E/M:ℝ)*k
    let d := Complex.I*(E*Real.sqrt v/(m*M):ℝ)*k
    density (M/E) f g g d
  else 0

theorem twisted_closed {m E v : ℝ} (h : E^2≤m^2+v) (f k : ℂ) :
    twistedCut m E v f k=0 := if_neg (not_lt.mpr h)

private theorem twist_spin_identity {x c B τ : ℝ} (hx : x≠0)
    (qB : B^2=1-x^2) (qc : c^2=τ-(1/x)^2) (f k : ℂ) :
    2*Complex.normSq (f+k)+Complex.normSq ((x:ℂ)*f+(1/x:ℝ)*k)+
      B^2*Complex.normSq (Complex.I*(c:ℂ)*k) =
    3*Complex.normSq (f+k)+(τ*Complex.normSq k-Complex.normSq f)*B^2 := by
  rw [Complex.normSq_mul (Complex.I*c) k,Complex.normSq_mul,Complex.normSq_I,one_mul,
    Complex.normSq_ofReal,←sq,qc,qB]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero]
  field_simp
  ring

/-- Both transverse triplets, the axial triplet, and the axial singlet
of the rotated Dirac--Pauli current, with the massive phase space. -/
theorem twisted_cut {m E v : ℝ} (hm : 0<m) (hE : 0<E) (hv : 0≤v) (cut : m^2+v<E^2)
    (f k : ℂ) :
    twistedCut m E v f k = cutPolynomial (E^2/m^2) (beta m E v) f k := by
  let M := twNorm m v
  let x := M/E
  have hm' : 0<M := Real.sqrt_pos.mpr (by positivity)
  have M2 : M^2=m^2+v := Real.sq_sqrt (by positivity)
  have hx : 0<x := div_pos hm' hE
  have hx' : x≤1 := (div_le_one hE).mpr
    ((sq_le_sq₀ hm'.le hE.le).mp (M2.le.trans cut.le))
  have inv : E/M=1/x := by dsimp [x]; field_simp
  have norm : speed x=beta m E v := by unfold speed beta x; rw [div_pow,M2]
  have prod : (x:ℂ)*((E/M:ℝ):ℂ)=1 := by rw [inv]; push_cast; field_simp [show (x:ℂ)≠0 by exact_mod_cast hx.ne']
  have c2 : (E*Real.sqrt v/(m*M))^2=E^2/m^2-(1/x)^2 := by
    rw [←inv,div_pow,mul_pow,Real.sq_sqrt hv]
    field_simp; nlinarith only [M2]
  have B2 : beta m E v^2=1-x^2 := by rw [beta_sq hE cut.le]; dsimp [x]; rw [div_pow,M2]
  have id := twist_spin_identity hx.ne' B2 c2 f k
  rw [twistedCut,if_pos cut]
  change density x f _ _ _=_
  rw [density,spin_sum_formula hx.le hx',norm,←mul_assoc (x:ℂ),prod,one_mul,inv,id]
  unfold cutPolynomial; ring

/-- The magnetic and singlet coefficients used in the density are the
actual entries of the unitarily rotated one-photon operator. -/
theorem rotated_insertion {m E v : ℝ} (hm : 0<m) (hv : 0≤v) (f k : ℂ) (i : Fin 3) :
    let M := twNorm m v
    let U := chiral (large (m/M)) (small (m/M))
    Uᴴ * (f • alphaMatrix i + (((E/m:ℝ):ℂ)*k) • spaceMatrix i) * U =
      current i f (((E/M:ℝ):ℂ)*k) (Complex.I*((E*Real.sqrt v/(m*M):ℝ):ℂ)*k) := by
  intro M U
  have mp : 0<M := Real.sqrt_pos.mpr (by positivity)
  have shell : M^2=m^2+(Real.sqrt v)^2 := by rw [Real.sq_sqrt hv]; exact Real.sq_sqrt (by positivity)
  obtain ⟨_,_,dir,mag⟩ := mass_rotation hm mp (Real.sqrt_nonneg v) shell i
  change Uᴴ*alphaMatrix i*U=alphaMatrix i at dir
  change Uᴴ*spaceMatrix i*U=_ at mag
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,dir,mag,smul_add,smul_smul,current]
  have mn : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have Mn : (M:ℂ)≠0 := by exact_mod_cast mp.ne'
  match_scalars <;> field_simp [mn,Mn]

theorem rotated_spectral_density {m E v : ℝ} (hm : 0<m) (hE : 0<E) (hv : 0≤v) (cut : m^2+v<E^2)
    (f k : ℂ) :
    let M := twNorm m v
    let x := M/E
    let U := chiral (large (m/M)) (small (m/M))
    speed x*(∑ i : Fin 3, intensity (row (large x) (small x)
      (Uᴴ*(f • alphaMatrix i+(((E/m:ℝ):ℂ)*k) • spaceMatrix i)*U)))/(24*π^2) =
        cutPolynomial (E^2/m^2) (beta m E v) f k := by
  dsimp only
  rw [←twisted_cut hm hE hv cut,twistedCut,if_pos cut]
  dsimp only [density,spinSum]
  simp_rw [rotated_insertion hm hv]
  simp only [ite_self]

/-- The derivative belongs to the spinor density itself. At zero shift
the formula is the right derivative of the physical reference. -/
theorem shifted_density_derivative {m E v : ℝ} (hm : 0<m) (hE : 0<E) (hv : 0≤v)
    (cut : m^2+v<E^2) (f k : ℂ) :
    HasDerivWithinAt (fun t => twistedCut m E t f k)
      (-(massForm (E^2/m^2) (beta m E v) f k)/(16*π^2*E^2*beta m E v)) (Ici 0) v := by
  apply (cutPolynomial_derivative hE cut f k).hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds cut)] with t ht hb
    exact twisted_cut hm hE ht hb f k
  · exact twisted_cut hm hE hv cut f k

theorem shifted_mass_identity {m E v : ℝ} (hm : 0<m) (hE : 0<E) (hv : 0<v)
    (cut : m^2+v<E^2) (f k : ℂ) :
    -16*π^2*E^2*beta m E v*deriv (fun t => twistedCut m E t f k) v =
      massForm (E^2/m^2) (beta m E v) f k := by
  have inside := (shifted_density_derivative hm hE hv.le cut f k).hasDerivAt (Ici_mem_nhds hv)
  rw [inside.deriv]
  have bp : 0<beta m E v := Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr cut))
  field_simp

theorem shifted_strict_loss {m E v : ℝ} (hm : 0<m) (hE : 0<E) (hv : 0<v)
    (cut : m^2+v<E^2) {f k : ℂ} (h : f≠0 ∨ k≠0) :
    deriv (fun t => twistedCut m E t f k) v<0 := by
  rw [((shifted_density_derivative hm hE hv.le cut f k).hasDerivAt (Ici_mem_nhds hv)).deriv]
  have bp : 0<beta m E v := Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr cut))
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (massForm_strict hm hE hv cut h)) (by positivity)

end UV.PauliCut

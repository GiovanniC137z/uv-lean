import UV.ContinueCollarGreenBasis
import UV.ContinueCollarGreenInverse
import UV.ChargedBridgeEigenmode

/-! Construct a normalized lowest classical mode on the quartic radial
interval. Its energy is the reciprocal norm of the explicit compact
Green operator. Both Dirichlet endpoints and the singular potential
are part of the comparison class. -/

noncomputable section
open MeasureTheory Filter Set Real
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace Topology
namespace UV.CollarEigenmode

structure NormalizedDirichletMode (j energy : ℝ) (u g : ℝ → ℝ) : Prop where
  cont : ContinuousOn u (Icc 0 1)
  zero : u 0 = 0
  one : u 1 = 0
  first : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r
  second : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential j r-energy)*u r) r
  normalized : (∫ r in Ioc (0:ℝ) 1, u r^2) = 1

theorem NormalizedDirichletMode.energy_floor {j energy : ℝ} {u g : ℝ → ℝ}
    (h : NormalizedDirichletMode j energy u g) : 2+j^2 < energy :=
  classical_energy_floor h.cont h.zero h.one h.first h.second h.normalized

theorem radial_norm (f : RealRadialL2) (u : ℝ → ℝ) (hf : ∀ᵐ r ∂radialMeasure, f r = u r) :
    (∫ r in Ioc (0:ℝ) 1, u r^2) = ‖f‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (hf.mono fun r h => by simp [h,pow_two])

private theorem green_ne_zero {c : ℝ} (hc : 0 < c) : greenOperator hc ≠ 0 := by
  let v := regularRadial (fun _ => (1:ℝ)) continuous_const
  have h := radial_norm v _ (regularRadial_coe _ _)
  have hn : ‖v‖^2 = 1 := by simpa using h.symm
  intro hzero
  have he : greenOperator hc v = greenOperator hc 0 := by rw [hzero]; rfl
  rw [greenOperator_injective hc he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hn
  exact zero_ne_one hn

private theorem green_response_of_mode {c energy : ℝ} (hc : 0 < c) {u g : ℝ → ℝ}
    (h : NormalizedDirichletMode (3*c) energy u g) (hC : Continuous u) :
    let f := regularRadial u hC
    greenOperator hc f = energy⁻¹ • f := by
  let f := regularRadial u hC
  let v := greenResponse c f
  let v' := greenGradient c u
  have hf := regularRadial_coe u hC
  have he : 0 < energy := (by positivity : 0 < 2+(3*c)^2).trans h.energy_floor
  have hv (r : ℝ) (hr : r ∈ Ioo 0 1) : v r = greenApplied c u r :=
    greenResponse_at_continuous hc f u hC hf hr
  have hz := greenResponse_dirichlet c f
  have D₁ (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt v (v' x) x := by
    apply (green_solves hc u hC hx).1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hv y hy
  have D₂ (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt v' (potential (3*c) x*v x-u x) x := by
    rw [hv x hx]
    exact (green_solves hc u hC hx).2
  have H := dirichlet_homogeneous_unique (u := fun x => u x-energy*v x)
    (g := fun x => g x-energy*v' x) hc (h.cont.sub (continuousOn_const.mul (greenResponse_continuous hc f).continuousOn))
    (by simp [v,h.zero,hz.1]) (by simp [v,h.one,hz.2])
    (fun x hx => (h.first x hx).sub ((D₁ x hx).const_mul energy)) (by
      intro x hx
      convert (h.second x hx).sub ((D₂ x hx).const_mul energy) using 1; ring)
  apply Lp.ext
  filter_upwards [greenOperator_coe hc f,Lp.coeFn_smul energy⁻¹ f,hf,
    ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with r hr hs hu hmem
  change (greenOperator hc f) r = (energy⁻¹ • f) r
  rw [hr,hs,Pi.smul_apply,smul_eq_mul,hu]
  change v r = energy⁻¹*u r
  have hz' := H r ⟨hmem.1.le,hmem.2⟩
  rw [sub_eq_zero.mp hz',←mul_assoc,inv_mul_cancel₀ he.ne',one_mul]

/-- The continuous extension by clamping the argument to the interval
does not impose extra regularity outside either boundary. -/
private theorem continuous_mode_extension {j E : ℝ} {u g : ℝ → ℝ} (h : NormalizedDirichletMode j E u g) :
    ∃ v : ℝ → ℝ, Continuous v ∧ NormalizedDirichletMode j E v g := by
  let q := fun r : ℝ => max 0 (min r 1)
  have hq : Continuous q := continuous_const.max (continuous_id.min continuous_const)
  have mem (r : ℝ) : q r ∈ Icc (0:ℝ) 1 := ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩
  have eq (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : q r = r := by simp [q,hr.1,hr.2]
  let v := u ∘ q
  have hc : Continuous v := h.cont.comp_continuous hq mem
  have hev (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : v r = u r := congrArg u (eq r hr)
  refine ⟨v,hc,hc.continuousOn, (hev 0 (by constructor <;> norm_num)).trans h.zero,
    (hev 1 (by constructor <;> norm_num)).trans h.one,?_,?_,?_⟩
  · intro x hx
    apply (h.first x hx).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hev y ⟨hy.1.le,hy.2.le⟩
  · intro x hx
    rw [hev x ⟨hx.1.le,hx.2.le⟩]
    exact h.second x hx
  · refine Eq.trans ?_ h.normalized
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with r hr
    rw [hev r ⟨hr.1.le,hr.2⟩]

theorem lowest_classical_mode {c : ℝ} (hc : 0 < c) :
    let E₀ := ‖greenOperator hc‖⁻¹
    (∃ u g : ℝ → ℝ, NormalizedDirichletMode (3*c) E₀ u g) ∧
    ∀ E u g, NormalizedDirichletMode (3*c) E u g → E₀ ≤ E := by
  let T := greenOperator hc
  have hn : T ≠ 0 := green_ne_zero hc
  obtain ⟨η,heta,v,hv,hev⟩ := compact_symmetric_eigenvector T (greenOperator_compact hc)
    (greenOperator_symmetric hc) hn
  have hη : η ≠ 0 := by intro hz; rw [hz,abs_zero] at heta; exact hn (norm_eq_zero.mp heta.symm)
  let f := ‖v‖⁻¹ • v
  have hfn : ‖f‖ = 1 := by simp [f,norm_smul,hv]
  have hfe : T f = η • f := by simp [f,hev,smul_comm η]
  obtain ⟨u,g,hcont,h0,h1,hfu,hdu,hdg⟩ := greenOperator_classical_mode hc hη f hfe
  have hmode : NormalizedDirichletMode (3*c) η⁻¹ u g :=
    ⟨hcont.continuousOn,h0,h1,hdu,hdg,by rw [radial_norm f u hfu,hfn,one_pow]⟩
  have hpos := (by positivity : 0 < 2+(3*c)^2).trans hmode.energy_floor
  have hη' := inv_pos.mp hpos
  rw [abs_of_pos hη'] at heta
  refine ⟨⟨u,g,heta ▸ hmode⟩,?_⟩
  intro E U G hU
  obtain ⟨U,hcU,hU⟩ := continuous_mode_extension hU
  let F := regularRadial U hcU
  have hF := radial_norm F U (regularRadial_coe U hcU)
  rw [hU.normalized] at hF
  have hFn : ‖F‖ = 1 := by nlinarith only [hF,norm_nonneg F]
  have hb := T.le_opNorm F
  rw [show T F = E⁻¹ • F from green_response_of_mode hc hU hcU,norm_smul,hFn,mul_one,mul_one,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ((by positivity : 0 < 2+(3*c)^2).trans hU.energy_floor))] at hb
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr ((by positivity : 0 < 2+(3*c)^2).trans hU.energy_floor)) hb

/-- A real unit source at the top positive Green eigenvalue. -/
theorem lowest_green_vector {c : ℝ} (hc : 0<c) :
    ∃ f : RealRadialL2, ‖f‖=1 ∧ 0<‖greenOperator hc‖ ∧
      greenOperator hc f = ‖greenOperator hc‖ • f := by
  obtain ⟨u,g,h⟩ := (lowest_classical_mode hc).1
  obtain ⟨u,hC,h⟩ := continuous_mode_extension h
  let f := regularRadial u hC
  have hn := (radial_norm f u (regularRadial_coe u hC)).symm.trans h.normalized
  refine ⟨f,by nlinarith [norm_nonneg f],norm_pos_iff.mpr (green_ne_zero hc),?_⟩
  simpa only [inv_inv] using green_response_of_mode hc h hC

end UV.CollarEigenmode

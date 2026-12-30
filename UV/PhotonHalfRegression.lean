import UV.PhotonHalfPackets
/-! Orthogonal regression onto the entire time-zero field in the Gaussian
Hilbert space. Its closed span contains all continuum zero-time packets. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace
namespace UV.PhotonHalf

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ρ : Measure K} {x : ℝ → (K → E) → H} {u v : K → E}

def free (ρ : Measure K) (x : ℝ → (K → E) → H) :=
  ∀ t s u v, packet ρ u → packet ρ v → ⟪x t u,x s v⟫ = ∫ k,raw u v t s k ∂ρ

def cut (ρ : Measure K) (x : ℝ → (K → E) → H) :=
  (Submodule.span ℝ {y | ∃ a, packet ρ a ∧ x 0 a = y}).topologicalClosure

instance cutComplete : CompleteSpace (cut ρ x) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def fluct (ρ : Measure K) (x : ℝ → (K → E) → H) (t : ℝ) (u : K → E) :=
  x t u - (cut ρ x).starProjection (x t u)

omit [CompleteSpace H] in
theorem orth (hx : free ρ x) (hu : packet ρ u) (t : ℝ) :
    x t u - x 0 (damp t u) ∈ (cut ρ x)ᗮ := by
  rw [cut,Submodule.orthogonal_closure]
  intro y hy
  refine Submodule.span_induction (p:=fun y _ => ⟪y,x t u - x 0 (damp t u)⟫=0)
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨v,hv,rfl⟩
    rw [inner_sub_right,hx _ _ _ _ hv hu,hx _ _ _ _ hv (shrink t hu),sub_eq_zero]
    apply integral_congr_ae
    filter_upwards with k
    simp only [raw,damp,real_inner_smul_right,g,sub_self,zero_sub,abs_neg,abs_zero,
      mul_zero,Real.exp_zero]
    ring
  · simp
  · intro a b _ _ ha hb
    rw [inner_add_left,ha,hb,add_zero]
  · intro r a _ ha
    rw [real_inner_smul_left,ha,mul_zero]

theorem regression (hx : free ρ x) (hu : packet ρ u) (t : ℝ) :
    (cut ρ x).starProjection (x t u) = x 0 (damp t u) := by
  have hh : x 0 (damp t u) ∈ cut ρ x := Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨_,shrink t hu,rfl⟩)
  have h := (Submodule.starProjection_apply_eq_zero_iff (K:=cut ρ x)).mpr (orth hx hu t)
  rw [map_sub,Submodule.starProjection_eq_self_iff.mpr hh,sub_eq_zero] at h
  exact h

end UV.PhotonHalf

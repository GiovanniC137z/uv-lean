import UV.MagneticRateHeat

/-! Reassemble bounded operators on the radial fibres into a bounded
operator on the full angular sum. The indices of two distinct radial
bases need not be definitionally equal. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ExpandedNormalWord
abbrev Slot (j : ℤ) := canonicalNormalWordSpectra.index j
abbrev Row (j : ℤ) := ℓ²(Slot j,ℂ)
abbrev FamilyOp := (j : ℤ) → Row j →L[ℂ] Row j

theorem square_sum {ι : Type} (u : ℓ²(ι,ℂ)) :
    HasSum (fun i => ‖u i‖^2) (‖u‖^2) := by
  have hp : 0<(2:ℝ≥0∞).toReal := by norm_num
  have hs := ((lp.memℓp u).summable hp).hasSum
  rw [←lp.norm_rpow_eq_tsum hp] at hs
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs

theorem row_mass (v : ModeSpace) :
    (∀ j : ℤ,Summable (fun i : Slot j => ‖v ⟨j,i⟩‖^2)) ∧
      Summable (fun j : ℤ => ∑' i : Slot j,‖v ⟨j,i⟩‖^2) :=
  (summable_sigma_of_nonneg (f:=fun p : ModeIndex => ‖v p‖^2)
    (fun _ => sq_nonneg _)).mp (square_sum v).summable

def row (j : ℤ) (v : ModeSpace) : Row j :=
  ⟨fun i => v ⟨j,i⟩,by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (row_mass v).1 j⟩

theorem row_parseval (v : ModeSpace) : HasSum (fun j => ‖row j v‖^2) (‖v‖^2) :=
  (square_sum v).sigma (fun j => square_sum (row j v))

theorem row_add (j : ℤ) (v w : ModeSpace) : row j (v+w)=row j v+row j w := by
  apply lp.ext
  rfl

theorem row_smul (j : ℤ) (c : ℂ) (v : ModeSpace) : row j (c • v)=c • row j v := by
  apply lp.ext
  rfl

variable {K : ℝ} (T : FamilyOp) (hp : 0≤K) (h : ∀ j,‖T j‖≤K)

def unpack (T : FamilyOp) (v : ModeSpace) (p : ModeIndex) :=
  T p.1 (row p.1 v) p.2

theorem unpack_bound (_hp' : 0≤K) (h' : ∀ j,‖T j‖≤K) (v : ModeSpace) :
    Summable (fun p => ‖unpack T v p‖^2) ∧ (∑' p,‖unpack T v p‖^2) ≤ (K*‖v‖)^2 := by
  have hr (j : ℤ) : HasSum (fun i : Slot j => ‖unpack T v ⟨j,i⟩‖^2)
      (‖T j (row j v)‖^2) := square_sum (ι:=Slot j) (T j (row j v))
  have hb (j : ℤ) : ‖T j (row j v)‖^2 ≤ K^2*‖row j v‖^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((T j).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h' j) (norm_nonneg _))) 2
  have hs := (row_parseval v).mul_left (K^2)
  have hx := hs.summable.of_nonneg_of_le (fun j => sq_nonneg _) hb
  have hd : Summable (fun p => ‖unpack T v p‖^2) :=
    (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun j => (hr j).summable,hx.congr fun j => (hr j).tsum_eq.symm⟩
  refine ⟨hd,?_⟩
  rw [←(hd.hasSum.sigma hr).tsum_eq,mul_pow]
  exact (hx.tsum_le_tsum hb hs.summable).trans_eq hs.tsum_eq

def angularMap (hp : 0≤K) (h : ∀ j,‖T j‖≤K) : ModeSpace →ₗ[ℂ] ModeSpace where
  toFun v := ⟨unpack T v,by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (unpack_bound T hp h v).1⟩
  map_add' v w := by
    apply lp.ext
    funext p
    change unpack T (v+w) p=unpack T v p+unpack T w p
    rw [unpack,row_add,map_add]
    rfl
  map_smul' c v := by
    apply lp.ext
    funext p
    change unpack T (c • v) p=c*unpack T v p
    rw [unpack,row_smul,map_smul]
    rfl

theorem angularMap_norm (v : ModeSpace) : ‖angularMap T hp h v‖≤K*‖v‖ := by
  apply lp.norm_le_of_tsum_le (by norm_num) (by positivity)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  exact (unpack_bound T hp h v).2

def angularOp (hp : 0≤K) (h : ∀ j,‖T j‖≤K) : NOp :=
  (angularMap T hp h).mkContinuous K (angularMap_norm T hp h)

theorem angularOp_norm : ‖angularOp T hp h‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_bound _ hp (angularMap_norm T hp h)

theorem angularOp_row (j : ℤ) (v : ModeSpace) :
    row j (angularOp T hp h v)=T j (row j v) := by
  apply lp.ext
  rfl

end UV.HorizontalField

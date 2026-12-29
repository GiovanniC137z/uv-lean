import UV.RelativisticFlightMajorant

/-! The normalized one-jump cost separates the full spatial heat mixture from the law of visits and the moving time weight. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

def constant (d:ℝ):=H d^2+second
theorem constant_nn (d:ℝ):0≤constant d:=add_nonneg (sq_nonneg _) second_nn

def fee (d:ℝ) (p:S) (W:Visit→ℂ) (x:Event):=lifted d p x.1*‖W x.2‖^2
variable {W:Visit→ℂ} {d:ℝ} {p e:S}
theorem lifted_i (d m:ℝ) (p:S):Integrable (lifted d p) (leaps m):=
  (loss_speed_int m (L p)).mul_prod ((integrable_const _).add (heat_moments 2))

theorem lifted_mass (hm:0<m) (d:ℝ) (p:S):
    (∫ z,lifted d p z ∂leaps m)=psi m (L p)*constant d:=by
  rw [show lifted d p=(fun z=>loss (L p) z.1*(H d^2+‖z.2‖^2)) from rfl,
    integral_prod_mul (loss (L p)) (fun z:S=>H d^2+‖z‖^2),loss_speed_mass hm,
    integral_add (integrable_const _) (heat_moments 2),integral_const,
    show heat.real univ=1 by simp,one_smul];rfl

theorem fee_m (d:ℝ) (p:S) (a:Measurable W):Measurable (fee d p W):=
  ((lifted_m ..).comp measurable_fst).mul ((a.comp measurable_snd).norm.pow_const 2)
theorem fee_nn (d:ℝ) (p:S) (W:Visit→ℂ) (x:Event):0≤fee d p W x:=
  mul_nonneg (lifted_pos ..) (sq_nonneg _)
theorem visit_i (T:ℝ) (a:Measurable W) (b:∀ z,‖W z‖≤1):
    Integrable (fun z=>‖W z‖^2) ((slab T).prod visits):=
  (integrable_const (1:ℝ)).mono' (a.norm.pow_const _).aestronglyMeasurable
    (.of_forall fun z=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_one₀ (norm_nonneg _) (b z))

theorem fee_i (d m T:ℝ) (p:S) (a:Measurable W) (b:∀ z,‖W z‖≤1):
    Integrable (fee d p W) (Measure.sum (bins m T)):=by
  rw [all_bins]
  exact (lifted_i ..).mul_prod (visit_i T a b)
theorem fee_cost (hm:0<m) (d T:ℝ) (p:S) (W:Visit→ℂ):
    (∫ x,fee d p W x ∂Measure.sum (bins m T))≤
      constant d*(L p*(∫ u,‖W u‖^2 ∂(slab T).prod visits)):=by
  rw [all_bins,show fee d p W=(fun x=>lifted d p x.1*‖W x.2‖^2) from rfl,
    integral_prod_mul (lifted d p) (fun u=>‖W u‖^2),lifted_mass hm,←mul_assoc,mul_comm (constant d)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (psi_bound hm (L_pos p).le)
    (constant_nn d)) (integral_nonneg fun _=>sq_nonneg _)

theorem marked_size (p e:S) (W:Visit→ℂ) (i:Slot) (w:Track):
    ‖horizontal p e W i w‖=‖ray p e (jump i w)‖*‖W (mark i w).2‖:=by
  rw [horizontal,norm_mul,norm_mul,cis_norm,mul_one,mul_comm];rfl
theorem marked_B (h:‖e‖≤1) (g:0<d) (l:d≤‖p‖) (W:Visit→ℂ) (i:Slot) (w:Track):
    (L p*‖horizontal p e W i w‖)^2≤fee d p W (mark i w):=by
  rw [marked_size,←mul_assoc,mul_pow,fee]
  exact mul_le_mul_of_nonneg_right (raised_square g l h (mark i w).1) (sq_nonneg _)


end UV.Flight

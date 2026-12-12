import UV.ThermalFinishObservables

/-! Actual sampled Wilson segments and point primitives. Independent
straight-link parameters are integrated before or after the Gaussian
expectation with identical results at each finite order. -/
noncomputable section
open MeasureTheory Set
namespace UV.SectorPlane.Instantaneous.ElectricLaw

variable {δ : Fin 3 → ℝ} {d b : ℝ} {hd : 0 < d} {hδ : ∀ i, d ≤ δ i} {hb : 0 ≤ b}

variable (W : ElectricLaw hd hδ hb)

/-- Each port reads the primitive or an actual unit coordinate of the
transverse field, including when a probe occurs several times. -/
def read (i : Port) (r : Depth) (x : TwoBandPoint) (z : Sample) :=
  match i with
  | none => W.P (r,z) x
  | some a => W.A (r,z) x (spectralMarkSpatialUnit a).val

theorem read_eq (i : Port) (r : Depth) (x : TwoBandPoint) (z : Sample) :
    W.read i r x z = W.Z i (r,x) z := by
  cases i
  · rfl
  · exact W.coordinate _ _ _

theorem product_wick {k : ℕ} (i : Fin k → Port) (r : Depth) (T : ℝ)
    (x : Fin k → ℝ → TwoBandPoint) (hx : ∀ j, Measurable (x j))
    (ht : ∀ j a, |(x j a).1| ≤ T) (μ : Fin k → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] :
    let O := fun z => ∏ j, ∫ t, W.read (i j) r (x j t) z ∂μ j
    let K := fun (θ : Fin k → ℝ) j l =>
      ∫ w, line δ b (i j) (i l) (r,x j (θ j)) (r,x l (θ l)) w ∂orderedTorusTransferMeasure
    Integrable O W.ν ∧ (∫ z, O z ∂W.ν) =
      ∫ θ, osWickMoment (K θ) k (List.ofFn (id : Fin k → Fin k)) ∂Measure.pi μ := by
  intro O K
  let f := fun (θ : Fin k → ℝ) j z => W.Z (i j) (r,x j (θ j)) z
  let l := List.ofFn (id : Fin k → Fin k)
  have h := W.integrated_wick (Measure.pi μ) i r T (fun θ j => x j (θ j))
    (fun j => (hx j).comp (measurable_pi_apply j)) (fun _ j => ht j _) l
  have he : O = fun z => ∫ θ, osMonomial (f θ) l z ∂Measure.pi μ := by
    funext z
    simp only [O,read_eq,f,l,osMonomial,List.map_ofFn,List.prod_ofFn,Function.comp_def,id_eq]
    exact (integral_fintype_prod_eq_prod (fun j t => W.Z (i j) (r,x j t) z) (μ:=μ)).symm
  rw [he]
  refine ⟨h.1.integral_prod_right,?_⟩
  simpa only [l,List.length_ofFn] using h.2

/-- Reconstruct the horizontal phase integral by its three physical
components. The identity holds almost surely at each fixed time and
each lifted displacement. -/
theorem spatial_integral (r : Depth) (t : ℝ) (x u : Spatial) :
    ∀ᵐ z ∂W.ν, (∫ a in (0:ℝ)..1, W.A (r,z) (t,x+a • u) u) =
      ∑ i : Fin 3, u i * ∫ a in (0:ℝ)..1, W.read (some i) r (t,x+a • u) z := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let f (i : Fin 3) (a : ℝ) z := W.read (some i) r (t,x+a • u) z
  have h (i) : Integrable (fun p : ℝ × Sample => f i p.1 p.2) (μ.prod W.ν) := by
    have h1 := W.integrated_wick μ (fun _ : Unit => some i) r |t|
      (fun s _ => (t,x+s • u)) (fun _ => by fun_prop) (fun _ _ => le_rfl) [()]
    simpa only [f,read_eq,osMonomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using h1.1
  have he (a : ℝ) (z : Sample) : W.A (r,z) (t,x+a • u) u = ∑ i, u i * f i a z := by
    simp only [f,read_eq,A,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  filter_upwards [ae_all_iff.mpr (fun i => (h i).prod_left_ae)] with z hz
  simp only [intervalIntegral.integral_of_le zero_le_one,he]
  rw [integral_finset_sum _ (fun i _ => (hz i).const_mul (u i))]
  simp only [integral_const_mul,f,μ]

end UV.SectorPlane.Instantaneous.ElectricLaw

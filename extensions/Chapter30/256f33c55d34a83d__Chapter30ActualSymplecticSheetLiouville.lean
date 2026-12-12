import CannasHarness.Chapter30ActualLiouvilleBorelChangeOfVariables

/-! The actual signed top form and chart change-of-variables give
Liouville equality on one injective sheet of a smooth symplectic
map. A global symplectomorphism is not required. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
open Function Set MeasureTheory Topology
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30FiniteCoverVolume
open Ch30ActualTopWedge

variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [ChartedSpace (RealCoordinates (2*n)) N]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ N] [MeasurableSpace N]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] in
theorem actual_smooth_symplectic_pullback_signed_parametrized_volume
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (f : M→N) (hf : ContMDiff IE IE ∞ f) (hP : Form.pullback f v.form=w.form)
    (e : ES→M) (y : ES) (he : ContMDiffAt IE IE ∞ e y) :
    actualSignedLiouvilleInCoordinates v (f ∘ e) y=actualSignedLiouvilleInCoordinates w e y := by
  have d := mfderiv_comp y (hf.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  have h : Form.pullback (E := ES) (F := ES) (f ∘ e) (actualOriginalSmoothSymplecticVolume v) y =
      Form.pullback (E := ES) (F := ES) e
        (Form.pullback (E := ES) (F := ES) f (actualOriginalSmoothSymplecticVolume v)) y := by
    ext z
    change actualOriginalSmoothSymplecticVolume v (f (e y)) (mfderiv IE IE (f ∘ e) y ∘ z) =
      actualOriginalSmoothSymplecticVolume v (f (e y))
        (mfderiv IE IE f (e y) ∘ (mfderiv IE IE e y ∘ z))
    rw [d]
    rfl
  rw [actual_signed_liouville_coordinates_eq_native_top_eval,
    actual_signed_liouville_coordinates_eq_native_top_eval,h,
    actual_native_normalized_symplectic_volume_pullback_of_two_form w v f hP]

/-- For any Borel subset of one actual pair of charts on which the
given smooth symplectic map is injective, its image has the same
Liouville mass. No global inverse or assumed volume derivative. -/
theorem actual_smooth_symplectic_liouville_image_on_injective_chart_pair
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v)
    (f : M→N) (hf : ContMDiff IE IE ∞ f) (hP : Form.pullback f v.form=w.form)
    (p : M) (q : N) (A : Set M) (hA : MeasurableSet A)
    (hp : A⊆(chartAt ES p).source) (hq : MapsTo f A (chartAt ES q).source)
    (hInj : InjOn f A) :
    ν.measure (f '' A)=η.measure A := by
  classical
  let c := chartAt ES p
  let U := c.target ∩ (c.symm : ES→M) ⁻¹' A
  let e : ES→N := f ∘ c.symm
  let g : ES→M := c.target.piecewise (c.symm : ES→M) (fun _ => p)
  have hg : Measurable g :=
    c.symm.continuousOn.measurable_piecewise continuousOn_const c.open_target.measurableSet
  have hUeq : U=c.target ∩ g ⁻¹' A := by
    ext y
    by_cases h : y∈c.target
    · simp [U,g,h]
    · simp [U,h]
  have hU : MeasurableSet U := hUeq ▸ c.open_target.measurableSet.inter (hg hA)
  have hUT : U⊆c.target := inter_subset_left
  have hUp : MapsTo c.symm U A := fun _ h => h.2
  have hS : c.symm '' U=A := by
    ext x
    constructor
    · rintro ⟨_,h,rfl⟩
      exact hUp h
    · intro hx
      refine ⟨c x,⟨c.map_source (hp hx),?_⟩,c.left_inv (hp hx)⟩
      change c.symm (c x)∈A
      rwa [c.left_inv (hp hx)]
  have hF : e '' U=f '' A := by
    change (fun y : ES => f (c.symm y)) '' U=_
    rw [←Set.image_image (f : M→N) (c.symm : ES→M) U,hS]
  have hs (y : ES) (hy : y∈U) : ContMDiffAt IE IE ∞ c.symm y :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (hUT hy))
  have he (y : ES) (hy : y∈U) : ContMDiffAt IE IE ∞ e y := hf.contMDiffAt.comp y (hs y hy)
  have hInjective : InjOn e U := fun _ hx _ hy h =>
    c.symm.injOn (hUT hx) (hUT hy) (hInj (hUp hx) (hUp hy) h)
  rw [←hF,←hS,actual_liouville_image_change_variables_via_signed_form v ν q e U hU he hInjective
    (fun _ h => hq (hUp h)),η.local_density p U hU hUT]
  apply setLIntegral_congr_fun hU
  intro y hy
  change ENNReal.ofReal |actualSignedLiouvilleInCoordinates v (f ∘ c.symm) y| =
    ENNReal.ofReal (liouvilleDensity w p y)
  rw [actual_smooth_symplectic_pullback_signed_parametrized_volume w v f hf hP c.symm y (hs y hy)]
  exact congrArg ENNReal.ofReal (actual_signed_liouville_chart_abs w p y (hUT hy))

#print axioms actual_smooth_symplectic_pullback_signed_parametrized_volume
#print axioms actual_smooth_symplectic_liouville_image_on_injective_chart_pair
end CannasHarness.Smooth.Ch30FiniteCoverVolume

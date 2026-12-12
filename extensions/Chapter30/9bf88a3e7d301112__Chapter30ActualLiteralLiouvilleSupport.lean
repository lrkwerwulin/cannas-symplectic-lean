import CannasHarness.CodexAIGCVolume
import CannasHarness.Chapter30ActualSymplecticMatrixDetPositive
import CannasHarness.Chapter30ActualNativeChartHaarRegular
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The named ORIGINAL Liouville measure, not an analogue defined
with a replacement tensor or an assumed nonzero measure witness.
Its literal coordinate square-root determinant is positive at every
actual chart point, so every nonempty open set has positive mass. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30LiteralLiouville
open Ch30DirectRegularSource

section GeneralChart
variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
local notation "IF" => 𝓘(ℝ,F)

theorem actual_original_inverse_chart_derivative_bijective
    (p : X) (y : F) (hy : y∈(chartAt F p).target) :
    Bijective (mfderiv IF IF (chartAt F p).symm y : F→L[ℝ]F) := by
  let c := chartAt F p
  let A : F→L[ℝ]F := mfderiv IF IF c (c.symm y)
  let B : F→L[ℝ]F := mfderiv IF IF c.symm y
  have he : c.MDifferentiable IF IF := mdifferentiable_chart (I:=IF) p
  have hCh : (mfderiv IF IF (c ∘ c.symm) y : F→L[ℝ]F)=A.comp B :=
    mfderiv_comp y (he.mdifferentiableAt (c.map_target hy)) (he.mdifferentiableAt_symm hy)
  have hE : c ∘ c.symm =ᶠ[𝓝 y] (id : F→F) := by
    filter_upwards [c.open_target.mem_nhds hy] with a ha
    exact c.right_inv ha
  have h0 : A.comp B=ContinuousLinearMap.id ℝ F := by
    rw [←hCh, hE.mfderiv_eq (I:=IF) (I':=IF), mfderiv_id]
    rfl
  have h1 (u : F) : A (B u)=u := DFunLike.congr_fun h0 u
  have hIn : Injective B := fun u v huv =>
    (h1 u).symm.trans ((congrArg A huv).trans (h1 v))
  exact ⟨hIn,LinearMap.surjective_of_injective (f:=B.toLinearMap) hIn⟩

theorem actual_original_symplectic_coordinate_alternating_nonDegenerate
    (w : SymplecticForm F X) (p : X) (y : F) (hy : y∈(chartAt F p).target)
    (u : F) (h : ∀ v : F, Form.inChart w.form p y ![u,v]=0) : u=0 := by
  let c := chartAt F p
  let B : F→L[ℝ]F := mfderiv IF IF c.symm y
  have hBij := actual_original_inverse_chart_derivative_bijective p y hy
  have hND : B u=0 := by
    apply w.isSymplectic.2.2 (c.symm y) (B u)
    intro z
    obtain ⟨v,rfl⟩ := hBij.2 z
    have hv := h v
    change (w.form (c.symm y)) (B ∘ (![u,v] : Fin 2→F))=0 at hv
    have he : B ∘ (![u,v] : Fin 2→F) = ![B u,B v] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at hv
    exact hv
  exact hBij.1 (hND.trans (map_zero B).symm)
end GeneralChart

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "E" => RealCoordinates (2*n)

theorem actual_original_liouvilleDensity_pos
    (w : SymplecticForm E M) (p : M) (y : E) (hy : y∈(chartAt E p).target) :
    0 < liouvilleDensity w p y := by
  let b := (EuclideanSpace.basisFun (Fin (2*n)) ℝ).toBasis
  have hb (i : Fin (2*n)) : b i=EuclideanSpace.single i (1:ℝ) :=
    EuclideanSpace.basisFun_apply (Fin (2*n)) ℝ i
  have hDet := actual_nondegenerate_alternating_two_form_coordinate_det_pos b
    (Form.inChart w.form p y) (fun u h =>
      actual_original_symplectic_coordinate_alternating_nonDegenerate w p y hy u h)
  change 0<Real.sqrt (Matrix.det (show Matrix (Fin (2*n)) (Fin (2*n)) ℝ from
    fun i j => Form.inChart w.form p y ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]))
  apply Real.sqrt_pos.2
  simpa only [hb] using hDet

theorem actual_original_liouvilleDensity_continuousOn
    (w : SymplecticForm E M) (p : M) :
    ContinuousOn (liouvilleDensity w p) (chartAt E p).target := by
  let A : E→Matrix (Fin (2*n)) (Fin (2*n)) ℝ := fun y i j =>
    Form.inChart w.form p y ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]
  have hA : ContinuousOn A (chartAt E p).target := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (continuous_eval_const ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]).comp_continuousOn
      (w.isSymplectic.1 p).continuousOn
  change ContinuousOn (fun y => Real.sqrt (A y).det) (chartAt E p).target
  exact Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hA)

variable [MeasurableSpace M]

theorem actual_original_liouville_native_chart_haar_ac
    (w : SymplecticForm E M) (η : LiouvilleMeasure w) :
    NativeChartHaarAC η.measure (volume : Measure E) :=
  actual_native_chart_haar_ac_of_local_density η.measure volume
    (fun p y => ENNReal.ofReal (liouvilleDensity w p y)) η.local_density

/-- Positivity on all nonempty open source sets, stronger than the
nonzero premise needed by the finite-kernel criterion. -/
theorem actual_original_liouville_charges_nonempty_open
    (w : SymplecticForm E M) (η : LiouvilleMeasure w) :
    η.measure.IsOpenPosMeasure := by
  refine ⟨fun U hU hNE => ?_⟩
  obtain ⟨p,hpU⟩ := hNE
  let c := chartAt E p
  let z := c p
  let δ := liouvilleDensity w p z/2
  have hp : p∈c.source := mem_chart_source E p
  have hz : z∈c.target := c.map_source hp
  have hd : 0<liouvilleDensity w p z := actual_original_liouvilleDensity_pos w p z hz
  have hd0 : 0<δ := half_pos hd
  let W := c.target∩c.symm ⁻¹' U
  have hW : IsOpen W := c.symm.isOpen_inter_preimage hU
  have hzW : z∈W := ⟨hz,show c.symm z∈U from (c.left_inv hp).symm ▸ hpU⟩
  have hNear : {y : E | δ<liouvilleDensity w p y}∈𝓝 z :=
    ((actual_original_liouvilleDensity_continuousOn w p).continuousAt (c.open_target.mem_nhds hz))
      (Ioi_mem_nhds (half_lt_self hd))
  obtain ⟨V,hVG,hVo,hVz⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hzW) hNear)
  have hVm : MeasurableSet V := hVo.measurableSet
  have hVT : V⊆c.target := fun y hy => (hVG hy).1.1
  have hSub : c.symm '' V⊆U := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hVG hy).1.2
  have hBound : ∀ᵐ y ∂(volume : Measure E).restrict V,
      ENNReal.ofReal δ≤ENNReal.ofReal (liouvilleDensity w p y) :=
    (ae_restrict_iff' hVm).2 (Filter.Eventually.of_forall (fun y hy =>
      ENNReal.ofReal_le_ofReal ((hVG hy).2.le)))
  have hP : 0 < η.measure (c.symm '' V) := by
    rw [η.local_density p V hVm hVT]
    have hL : (∫⁻ _ in V, ENNReal.ofReal δ ∂(volume : Measure E)) ≤
        ∫⁻ y in V, ENNReal.ofReal (liouvilleDensity w p y) ∂(volume : Measure E) :=
      lintegral_mono_ae hBound
    rw [lintegral_const,Measure.restrict_apply_univ] at hL
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hd0).ne'
      (hVo.measure_pos (volume : Measure E) ⟨z,hVz⟩).ne').trans_le hL
  exact (hP.trans_le (measure_mono hSub)).ne'

theorem actual_original_liouville_nonzero [Nonempty M]
    (w : SymplecticForm E M) (η : LiouvilleMeasure w) : η.measure≠0 := by
  letI : η.measure.IsOpenPosMeasure := actual_original_liouville_charges_nonempty_open w η
  exact Measure.measure_univ_pos.mp (isOpen_univ.measure_pos η.measure univ_nonempty)

#print axioms actual_original_inverse_chart_derivative_bijective
#print axioms actual_original_symplectic_coordinate_alternating_nonDegenerate
#print axioms actual_original_liouvilleDensity_pos
#print axioms actual_original_liouvilleDensity_continuousOn
#print axioms actual_original_liouville_native_chart_haar_ac
#print axioms actual_original_liouville_charges_nonempty_open
#print axioms actual_original_liouville_nonzero
end CannasHarness.Smooth.Ch30LiteralLiouville

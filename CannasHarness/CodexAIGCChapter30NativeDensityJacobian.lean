import CannasHarness.CodexAIGCChapter30PrincipalChartCoefficient
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Function.Jacobian

/-! Cannas da Silva §30.3, physical203/printed195 b015–017. Native
Jacobian transformation of both two-form determinant density and the
absolute normalized signed-shuffle top coefficient. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology ENNReal Matrix
open Set Filter Module MeasureTheory
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch17HodgeCovector

section Linear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

private def nativeBilin (A : AlternatingFiber E 2) : LinearMap.BilinForm ℝ E :=
  let l := ContinuousLinearMap.coeLM ℝ (M := E) (N₃ := ℝ)
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  l.comp (C.symm.toLinearEquiv.toLinearMap.comp A.curryLeft.toLinearMap)

private theorem nativeBilin_apply (A : AlternatingFiber E 2) (u v : E) :
    nativeBilin A u v = A ![u,v] := by
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have h := congrArg (fun f : AlternatingFiber E 1 => f ![v]) (C.apply_symm_apply (A.curryLeft u))
  change nativeBilin A u v = A.curryLeft u ![v] at h
  exact h

private theorem nativeBilin_comp (A : AlternatingFiber F 2) (L : E →L[ℝ] F) :
    nativeBilin (A.compContinuousLinearMap L) = (nativeBilin A).comp L.toLinearMap L.toLinearMap := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [nativeBilin_apply]
  change A (L ∘ ![u,v]) = nativeBilin A (L u) (L v)
  rw [nativeBilin_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The exact skew matrix of the true native two-form on this ordered basis. -/
def nativeDensitySkew (b : Basis (Fin k) ℝ E) (A : AlternatingFiber E 2) :
    Matrix (Fin k) (Fin k) ℝ := fun i j => A ![b i,b j]

private theorem nativeDensitySkew_eq (b : Basis (Fin k) ℝ E) (A : AlternatingFiber E 2) :
    nativeDensitySkew b A = LinearMap.BilinForm.toMatrix b (nativeBilin A) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,nativeBilin_apply]
  rfl

/-- Exact common square-Jacobian law. The linear map may even be singular. -/
theorem nativeDensitySkew_det_pullback (b : Basis (Fin k) ℝ F) (c : Basis (Fin k) ℝ E)
    (A : AlternatingFiber F 2) (L : E →L[ℝ] F) :
    (nativeDensitySkew c (A.compContinuousLinearMap L)).det =
      (LinearMap.toMatrix c b L.toLinearMap).det^2 * (nativeDensitySkew b A).det := by
  rw [nativeDensitySkew_eq,nativeBilin_comp,LinearMap.BilinForm.toMatrix_comp b c,← nativeDensitySkew_eq,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem nativeDensitySqrt_det_pullback (b : Basis (Fin k) ℝ F) (c : Basis (Fin k) ℝ E)
    (A : AlternatingFiber F 2) (L : E →L[ℝ] F) :
    Real.sqrt (nativeDensitySkew c (A.compContinuousLinearMap L)).det =
      |(LinearMap.toMatrix c b L.toLinearMap).det| * Real.sqrt (nativeDensitySkew b A).det := by
  rw [nativeDensitySkew_det_pullback b c, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {m : ℕ}

/-- Signed normalized coefficient of the actual checked wedge power. -/
def nativeSignedTopCoefficient (b : Basis (Fin (2*m)) ℝ E) (A : AlternatingFiber E 2) : ℝ :=
  (↑m.factorial : ℝ)⁻¹ * fiberWedgePower b A m b

theorem nativeSignedTopCoefficient_pullback
    (b : Basis (Fin (2*m)) ℝ F) (c : Basis (Fin (2*m)) ℝ E)
    (A : AlternatingFiber F 2) (L : E →L[ℝ] F) :
    nativeSignedTopCoefficient c (A.compContinuousLinearMap L) =
      (LinearMap.toMatrix c b L.toLinearMap).det * nativeSignedTopCoefficient b A := by
  unfold nativeSignedTopCoefficient
  rw [cylinder_fiberWedgePower_pullback c b L A m]
  let f := fiberWedgePower b A m
  change (↑m.factorial : ℝ)⁻¹ * f.toAlternatingMap (L ∘ c) =
    (LinearMap.toMatrix c b L.toLinearMap).det *
      ((↑m.factorial : ℝ)⁻¹ * f.toAlternatingMap b)
  have h := DFunLike.congr_fun (f.toAlternatingMap.eq_smul_basis_det b) (L ∘ c)
  change f.toAlternatingMap (L ∘ c) = f.toAlternatingMap b * b.det (L ∘ c) at h
  rw [h,Module.Basis.det_apply]
  have he : b.toMatrix (L ∘ c) = LinearMap.toMatrix c b L.toLinearMap := by
    ext i j
    rw [Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply]
    rfl
  rw [he]
  ring

/-- If the two densities have been compared in a reference basis, their
comparison in every pullback frame now follows with the exact absolute Jacobian. -/
theorem nativeDensity_compare_pullback_of_reference
    (b : Basis (Fin (2*m)) ℝ F) (c : Basis (Fin (2*m)) ℝ E)
    (A : AlternatingFiber F 2) (L : E →L[ℝ] F)
    (h : Real.sqrt (nativeDensitySkew b A).det = |nativeSignedTopCoefficient b A|) :
    Real.sqrt (nativeDensitySkew c (A.compContinuousLinearMap L)).det =
      |nativeSignedTopCoefficient c (A.compContinuousLinearMap L)| := by
  rw [nativeDensitySqrt_det_pullback b c,nativeSignedTopCoefficient_pullback b c,abs_mul,h]

end Linear


section ChartMeasure
variable {m : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*m)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*m)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "V" => RealCoordinates (2*m)
local notation "IV" => 𝓘(ℝ,V)
private def nativeBasis (m : ℕ) : Basis (Fin (2*m)) ℝ (RealCoordinates (2*m)) :=
  (EuclideanSpace.basisFun _ _).toBasis

omit [MeasurableSpace M] [BorelSpace M] in
private theorem literalNativeDensity (w : SymplecticForm V M) (p : M) (y : V) :
    liouvilleDensity (n := m) w p y =
      Real.sqrt (nativeDensitySkew (nativeBasis m) (Form.inChart w.form p y)).det := by
  let A : AlternatingFiber V 2 := Form.inChart w.form p y
  let K : Matrix (Fin (2*m)) (Fin (2*m)) ℝ :=
    fun i j => A ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]
  have h : K = nativeDensitySkew (nativeBasis m) A := by
    ext i j
    simp [K,nativeDensitySkew,nativeBasis,EuclideanSpace.basisFun_apply]
  change Real.sqrt K.det = Real.sqrt (nativeDensitySkew (nativeBasis m) A).det
  rw [h]

/-- The chart density is from the actual form, not a chosen candidate
Lebesgue normalization or a postulated wedge coefficient. -/
def additionalChartLiouvilleDensity (w : SymplecticForm V M)
    (e : OpenPartialHomeomorph V M) (y : V) : ℝ :=
  Real.sqrt (nativeDensitySkew (nativeBasis m) (Form.pullback e w.form y)).det

omit [MeasurableSpace M] [BorelSpace M] in
private theorem actualAdditionalChartJacobian (w : SymplecticForm V M)
    (p : M) (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source) (y : V)
    (hy : y ∈ e.source) (hcy : e y ∈ (chartAt V p).source) :
    additionalChartLiouvilleDensity w e y =
      |LinearMap.det (fderiv ℝ ((chartAt V p) ∘ e) y).toLinearMap| *
        liouvilleDensity (n := m) w p ((chartAt V p) (e y)) := by
  let c := chartAt V p
  let T : V → V := c ∘ e
  let D := fderiv ℝ T y
  have hE : ContMDiffAt IV IV ∞ e y := he.contMDiffAt (e.open_source.mem_nhds hy)
  have hC : ContMDiffOn IV IV ∞ c c.source := contMDiffOn_chart
  have hCi : ContMDiffOn IV IV ∞ c.symm c.target := contMDiffOn_chart_symm
  have hT := (hC.contMDiffAt (c.open_source.mem_nhds hcy)).comp y hE
  have hS := hCi.contMDiffAt (c.open_target.mem_nhds (c.map_source hcy))
  have hg : c.symm ∘ T =ᶠ[𝓝 y] e := by
    filter_upwards [hE.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hcy)] with x hx
    exact c.left_inv hx
  have hD := mfderiv_comp y (hS.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))
  change mfderiv IV IV ((c.symm : V → M) ∘ T) y = _ at hD
  rw [hg.mfderiv_eq,mfderiv_eq_fderiv] at hD
  have hForm : Form.pullback e w.form y =
      (Form.inChart w.form p (T y)).compContinuousLinearMap D := by
    unfold Form.inChart Form.pullback
    change (w.form (e y)).compContinuousLinearMap (mfderiv IV IV e y) =
      ((w.form (c.symm (T y))).compContinuousLinearMap (mfderiv IV IV c.symm (T y))).compContinuousLinearMap D
    rw [show c.symm (T y) = e y from c.left_inv hcy,hD]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  unfold additionalChartLiouvilleDensity
  rw [hForm,nativeDensitySqrt_det_pullback (nativeBasis m) (nativeBasis m),LinearMap.det_toMatrix]
  exact congrArg (fun t : ℝ => |LinearMap.det D.toLinearMap| * t) (literalNativeDensity w p (T y)).symm

omit [BorelSpace M] in
/-- A real local change-of-coordinates theorem for the *bundled* Liouville
carrier, on a measurable subset of a chart overlap. No volume premise is
introduced for the auxiliary chart. This is not yet global fiber integration. -/
theorem liouvilleMeasure_additionalChart (w : SymplecticForm V M)
    (η : LiouvilleMeasure (n := m) w) (p : M) (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source)
    (U : Set V) (hU : MeasurableSet U)
    (hU' : U ⊆ e.source ∩ e ⁻¹' (chartAt V p).source) :
    η.measure (e '' U) = ∫⁻ y in U, ENNReal.ofReal (additionalChartLiouvilleDensity w e y) ∂volume := by
  let c := chartAt V p
  let T : V → V := c ∘ e
  have hC : ContMDiffOn IV IV ∞ c c.source := contMDiffOn_chart
  have hF (y : V) (hy : y ∈ U) : HasFDerivWithinAt T (fderiv ℝ T y) U y := by
    have hY := hU' hy
    have h := (hC.contMDiffAt (c.open_source.mem_nhds hY.2)).comp y
      (he.contMDiffAt (e.open_source.mem_nhds hY.1))
    exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hI : InjOn T U := by
    intro x hx y hy h
    exact e.injOn (hU' hx).1 (hU' hy).1 (c.injOn (hU' hx).2 (hU' hy).2 h)
  have ht : T '' U ⊆ c.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact c.map_source (hU' hy).2
  have ha : c.symm '' (T '' U) = e '' U := by
    ext q
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,(c.left_inv (hU' hy).2).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨T y,⟨y,hy,rfl⟩,c.left_inv (hU' hy).2⟩
  have hm : MeasurableSet (T '' U) := measurable_image_of_fderivWithin hU hF hI
  rw [← ha,η.local_density p (T '' U) hm ht]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hF hI]
  apply setLIntegral_congr_fun hU
  intro y hy
  change ENNReal.ofReal |LinearMap.det (fderiv ℝ T y).toLinearMap| *
    ENNReal.ofReal (liouvilleDensity (n := m) w p (T y)) =
    ENNReal.ofReal (additionalChartLiouvilleDensity w e y)
  rw [actualAdditionalChartJacobian w p e he y (hU' hy).1 (hU' hy).2,
    ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

end ChartMeasure

#print axioms nativeDensitySkew_det_pullback
#print axioms nativeDensitySqrt_det_pullback
#print axioms nativeSignedTopCoefficient_pullback
#print axioms nativeDensity_compare_pullback_of_reference
#print axioms liouvilleMeasure_additionalChart
end CannasHarness.Smooth.Ch30LocalDHDensity

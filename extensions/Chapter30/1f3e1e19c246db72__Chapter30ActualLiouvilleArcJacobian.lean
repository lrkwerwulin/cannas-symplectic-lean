import CannasHarness.CodexAIGCVolume
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Ring

/-! Narrow reproducibility bridge for the original Liouville
definitions. The determinant calculation is rederived without
the large historical signed-wedge provider closure. It applies
to genuine local chart jets with no input determinant law. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Manifold Module
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

section Tangent
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def bookLiouvilleBilin (A : E [⋀^Fin 2]→L[ℝ] ℝ) : LinearMap.BilinForm ℝ E :=
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)
  (ContinuousLinearMap.coeLM ℝ (M:=E) (N₃:=ℝ)).comp
    (C.symm.toLinearEquiv.toLinearMap.comp A.curryLeft.toLinearMap)

private theorem bookLiouvilleBilin_eval (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    bookLiouvilleBilin A u v=A ![u,v] := by
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)
  exact congrArg (fun f : E [⋀^Fin 1]→L[ℝ] ℝ => f ![v]) (C.apply_symm_apply (A.curryLeft u))

private theorem bookLiouvilleBilin_pullback (A : F [⋀^Fin 2]→L[ℝ] ℝ) (L : E→L[ℝ] F) :
    bookLiouvilleBilin (A.compContinuousLinearMap L)=
      (bookLiouvilleBilin A).comp L.toLinearMap L.toLinearMap := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [bookLiouvilleBilin_eval]
  change A (L ∘ ![u,v])=bookLiouvilleBilin A (L u) (L v)
  rw [bookLiouvilleBilin_eval]
  congr 1
  funext i
  fin_cases i <;> rfl

def bookLiouvilleSkew (b : Basis ι ℝ E) (A : E [⋀^Fin 2]→L[ℝ] ℝ) : Matrix ι ι ℝ :=
  fun i j => A ![b i,b j]

private theorem bookLiouvilleSkew_bilin [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) (A : E [⋀^Fin 2]→L[ℝ] ℝ) :
    bookLiouvilleSkew b A=(bookLiouvilleBilin A).toMatrix b := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,bookLiouvilleBilin_eval]
  rfl

theorem book_liouville_actual_linear_determinant [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ F) (e : Basis ι ℝ E) (A : F [⋀^Fin 2]→L[ℝ] ℝ) (L : E→L[ℝ] F) :
    (bookLiouvilleSkew e (A.compContinuousLinearMap L)).det=
      (LinearMap.toMatrix e b L.toLinearMap).det^2*(bookLiouvilleSkew b A).det := by
  rw [bookLiouvilleSkew_bilin,bookLiouvilleBilin_pullback,LinearMap.BilinForm.toMatrix_comp b e,
    ←bookLiouvilleSkew_bilin,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem book_liouville_actual_linear_sqrt_det [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ F) (e : Basis ι ℝ E) (A : F [⋀^Fin 2]→L[ℝ] ℝ) (L : E→L[ℝ] F) :
    Real.sqrt (bookLiouvilleSkew e (A.compContinuousLinearMap L)).det =
      |(LinearMap.toMatrix e b L.toLinearMap).det| * Real.sqrt (bookLiouvilleSkew b A).det := by
  rw [book_liouville_actual_linear_determinant b e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

end Tangent

section Coordinates
variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "V" => RealCoordinates (2*n)
local notation "IV" => 𝓘(ℝ,V)

def bookLiouvilleStandardBasis (n : ℕ) : Basis (Fin (2*n)) ℝ (RealCoordinates (2*n)) :=
  (EuclideanSpace.basisFun _ _).toBasis

/-- Literal coefficient of the pulled-back native form in a
fixed Euclidean coordinate model. -/
def bookLiouvilleOnActualChart (w : SymplecticForm V M) (e : V→M) (y : V) : ℝ :=
  Real.sqrt (bookLiouvilleSkew (bookLiouvilleStandardBasis n) (Form.pullback e w.form y)).det

theorem book_liouville_density_standard_basis (w : SymplecticForm V M) (p : M) (y : V) :
    liouvilleDensity (n:=n) w p y =
      Real.sqrt (bookLiouvilleSkew (bookLiouvilleStandardBasis n) (Form.inChart w.form p y)).det := by
  let A : V [⋀^Fin 2]→L[ℝ] ℝ := Form.inChart w.form p y
  let K : Matrix (Fin (2*n)) (Fin (2*n)) ℝ := fun i j =>
    A ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]
  have hK : K=bookLiouvilleSkew (bookLiouvilleStandardBasis n) A := by
    ext i j
    simp [K,bookLiouvilleSkew,bookLiouvilleStandardBasis,EuclideanSpace.basisFun_apply]
  change Real.sqrt K.det=_
  rw [hK]

/-- A genuine chart-transition derivative at a single point;
the source need not be a globally supplied partial homeomorphism
for the pointwise coefficient law. -/
theorem actual_book_liouville_coordinate_jacobian
    (w : SymplecticForm V M) (p : M) (e : V→M) (y : V)
    (he : ContMDiffAt IV IV ∞ e y) (hy : e y∈(chartAt V p).source) :
    bookLiouvilleOnActualChart w e y =
      |LinearMap.det (fderiv ℝ ((chartAt V p)∘e) y).toLinearMap| *
        liouvilleDensity (n:=n) w p ((chartAt V p) (e y)) := by
  let c := chartAt V p
  let t : V→V := c∘e
  let D : V→L[ℝ] V := fderiv ℝ t y
  have hC : ContMDiffOn IV IV ∞ c c.source := contMDiffOn_chart
  have hCi : ContMDiffOn IV IV ∞ c.symm c.target := contMDiffOn_chart_symm
  have ht := (hC.contMDiffAt (c.open_source.mem_nhds hy)).comp y he
  have hi := hCi.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))
  have hEq : (c.symm : V→M)∘t =ᶠ[𝓝 y] e := by
    filter_upwards [he.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hy)] with z hz
    exact c.left_inv hz
  have hChain := mfderiv_comp y (hi.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))
  change mfderiv IV IV ((c.symm : V→M)∘t) y=_ at hChain
  rw [hEq.mfderiv_eq,mfderiv_eq_fderiv] at hChain
  have hPull : Form.pullback e w.form y =
      (Form.inChart w.form p (t y)).compContinuousLinearMap D := by
    unfold Form.inChart Form.pullback
    change (w.form (e y)).compContinuousLinearMap (mfderiv IV IV e y)=
      ((w.form (c.symm (t y))).compContinuousLinearMap (mfderiv IV IV c.symm (t y))).compContinuousLinearMap D
    rw [show c.symm (t y)=e y from c.left_inv hy,hChain]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  unfold bookLiouvilleOnActualChart
  rw [hPull,book_liouville_actual_linear_sqrt_det (bookLiouvilleStandardBasis n)
    (bookLiouvilleStandardBasis n),LinearMap.det_toMatrix,book_liouville_density_standard_basis]
  rfl

end Coordinates

#print axioms book_liouville_actual_linear_determinant
#print axioms book_liouville_actual_linear_sqrt_det
#print axioms book_liouville_density_standard_basis
#print axioms actual_book_liouville_coordinate_jacobian
end CannasHarness.Smooth.Ch30BookCircle

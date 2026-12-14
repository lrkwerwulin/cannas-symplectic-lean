import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The literal scalar covector and its native differential on the original moment map. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 330000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

variable {ι M E : Type*} [Fintype ι]
local notation "Y" => (ι → ℝ)

/-- The original real scalar component is evaluation of μ at the
specified finite marked direction. -/
def bookRadianMomentCovector (a : Y) : Y →L[ℝ] ℝ :=
  ∑ i, (a i) • (ContinuousLinearMap.proj i : Y →L[ℝ] ℝ)

theorem book_radian_moment_covector_apply (a b : Y) :
    bookRadianMomentCovector a b = ∑ i, a i * b i := by
  simp [bookRadianMomentCovector,smul_eq_mul]

/-- A genuine continuous covector reads exactly the same mark on a
single-coordinate source vector. -/
theorem book_radian_moment_covector_apply_single [DecidableEq ι] (a : Y) (i : ι) :
    bookRadianMomentCovector a (Pi.single i (1:ℝ)) = a i := by
  rw [book_radian_moment_covector_apply]
  calc
    _ = a i * (Pi.single i (1:ℝ) : Y) i := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        have hz : (Pi.single i (1:ℝ) : Y) j = 0 :=
          Pi.single_eq_of_ne (M := fun _ : ι => ℝ) hji (1:ℝ)
        rw [hz,mul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    _ = a i := by rw [Pi.single_eq_same,mul_one]

/-- Distinct literal real marks define distinct actual scalar functionals. -/
theorem book_radian_moment_covector_injective :
    Injective (bookRadianMomentCovector (ι:=ι)) := by
  classical
  intro a b h
  funext i
  have hi := DFunLike.congr_fun h (Pi.single i (1:ℝ))
  simpa only [book_radian_moment_covector_apply_single] using hi

def bookRadianMarkedScalarMoment (μ : M → Y) (a : Y) : M → ℝ :=
  bookRadianMomentCovector a ∘ μ

theorem book_radian_marked_scalar_moment_apply (μ : M → Y) (a : Y) (x : M) :
    bookRadianMarkedScalarMoment μ a x = ∑ i, a i * μ x i :=
  book_radian_moment_covector_apply a (μ x)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IY" => 𝓘(ℝ,ι→ℝ)

def bookRadianMarkedScalarMomentJet (μ : M → Y) (a : Y) (x : M) : E →L[ℝ] ℝ :=
  mfderiv IE IR (bookRadianMarkedScalarMoment μ a) x

theorem book_radian_marked_scalar_moment_smooth
    (μ : M → Y) (hμ : ContMDiff IE IY ∞ μ) (a : Y) :
    ContMDiff IE IR ∞ (bookRadianMarkedScalarMoment μ a) :=
  (bookRadianMomentCovector a).contDiff.contMDiff.comp hμ

/-- The actual scalar component has the true composite native derivative. -/
theorem book_radian_marked_scalar_moment_has_native_jet
    (μ : M → Y) (hμ : ContMDiff IE IY ∞ μ) (a : Y) (x : M) :
    HasMFDerivAt IE IR (bookRadianMarkedScalarMoment μ a) x
      ((bookRadianMomentCovector a).comp (mfderiv IE IY μ x)) := by
  let f := bookRadianMomentCovector a
  have hf : HasMFDerivAt IY IR f (μ x) f := f.hasFDerivAt.hasMFDerivAt
  exact hf.comp x ((hμ.mdifferentiableAt (by simp)).hasMFDerivAt)

/-- The native scalar jet factors through the actual full moment jet.
No assertion about the rank of the full moment jet is used. -/
theorem book_radian_marked_scalar_moment_jet_factor
    (μ : M → Y) (hμ : ContMDiff IE IY ∞ μ) (a : Y) (x : M) :
    bookRadianMarkedScalarMomentJet (E:=E) μ a x =
      (bookRadianMomentCovector a).comp (mfderiv IE IY μ x) :=
  (book_radian_marked_scalar_moment_has_native_jet μ hμ a x).mfderiv

end Cannas.ActualBookNearbyFree

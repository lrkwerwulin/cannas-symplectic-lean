import CannasHarness.Chapter26ActualHW20RayHamiltonian
import CannasHarness.Chapter25ActualHW19UnitaryAction
import CannasHarness.Chapter26ActualHW20ComplexPlanes

/-! The genuine original unitary one-parameter action in the actual
dehomogenized coordinates, using the exact prior native exp orbit jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Complex ContinuousLinearMap
open scoped Matrix Matrix.Norms.Operator InnerProductSpace ComplexConjugate Topology
open scoped CannasHarness.Smooth.Ch25HW19Unitary
namespace CannasHarness.Smooth.Ch26HW20Hopf
open Ch25HW19Unitary Ch26HW20

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin (n+1))
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "M" => Matrix (Fin (n+1)) (Fin (n+1)) ℂ
local notation "U" => Matrix.unitaryGroup (Fin (n+1)) ℂ
local notation "K" => UnitaryModel (Fin (n+1))
local notation "IP" => inner ℂ
local instance : NormedAddCommGroup K := (skewAdjoint.submodule ℝ M).normedAddCommGroup
local instance : NormedSpace ℝ K :=
  inferInstanceAs (NormedSpace ℝ ↥(skewAdjoint.submodule ℝ M))

def ambientUnitaryGenerator (X : K) : E →L[ℂ] E :=
  ((X : M).toEuclideanLin).toContinuousLinearMap

theorem ambientUnitaryGenerator_skew (X : K) (z v : E) :
    IP (ambientUnitaryGenerator X z) v = -IP z (ambientUnitaryGenerator X v) := by
  have hX : (X : M)ᴴ = -(X : M) := X.property
  have h := matrix_euclidean_inner_right (X : M)ᴴ z v
  rw [Matrix.conjTranspose_conjTranspose,hX,map_neg] at h
  change IP z (-(X : M).toEuclideanLin v) = IP ((X : M).toEuclideanLin z) v at h
  rw [inner_neg_right] at h
  exact h.symm

private def affineEuclideanFromPi : (Fin (n+1) → ℂ) →L[ℝ] E :=
  ((WithLp.linearEquiv 2 ℝ (Fin (n+1) → ℂ)).symm.toLinearMap).toContinuousLinearMap

/-- The actual verified one-parameter unitary action, in Euclidean
coordinates rather than the product-norm presentation. -/
def unitaryRayCurve (X : K) (z : E) (t : ℝ) : E :=
  affineEuclideanFromPi
    ((actualUnitaryNatural (ι := Fin (n+1))).action (unitaryExp (t • X)) (WithLp.ofLp z))

theorem unitaryRayCurve_zero (X : K) (z : E) : unitaryRayCurve X z 0 = z := by
  unfold unitaryRayCurve
  rw [zero_smul,unitaryExp_zero,actualUnitaryNatural_action]
  change WithLp.toLp 2 ((1 : M) *ᵥ WithLp.ofLp z) = z
  rw [Matrix.one_mulVec]

theorem unitaryRayCurve_hasDerivAt (X : K) (z : E) :
    HasDerivAt (unitaryRayCurve X z) (ambientUnitaryGenerator X z) 0 :=
  affineEuclideanFromPi.hasFDerivAt.comp_hasDerivAt 0
    (actualUnitaryExp_generates X (WithLp.ofLp z))

theorem unitaryRayCurve_stays_in_pivot (i : Fin (n+1)) (X : K) (z : E) (hi : z i ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), unitaryRayCurve X z t i ≠ 0 := by
  let f : ℝ → ℂ := fun t => unitaryRayCurve X z t i
  have hf : ContinuousAt f 0 :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.continuousAt.comp
      (unitaryRayCurve_hasDerivAt X z).continuousAt
  have h0 : f 0 ∈ ({0}ᶜ : Set ℂ) := by
    change unitaryRayCurve X z 0 i ≠ 0
    rwa [unitaryRayCurve_zero]
  exact hf.eventually (isOpen_compl_singleton.mem_nhds h0)

/-- Genuine coordinate orbit of the original group, checked near t=0
in the actual original chart. -/
def bookUnitaryPivotOrbit (i : Fin (n+1)) (X : K) (z : E) (t : ℝ) : A :=
  bookDehomog i (unitaryRayCurve X z t)

theorem bookUnitaryPivotOrbit_hasDerivAt (i : Fin (n+1)) (X : K) (z : E) (hi : z i ≠ 0) :
    HasDerivAt (bookUnitaryPivotOrbit i X z)
      (fderiv ℝ (bookDehomog i) z (ambientUnitaryGenerator X z)) 0 := by
  have h := ((bookDehomog_hasFDerivAt i z hi).restrictScalars ℝ).differentiableAt.hasFDerivAt
  have h' : HasFDerivAt (bookDehomog i) (fderiv ℝ (bookDehomog i) z) (unitaryRayCurve X z 0) := by
    rw [unitaryRayCurve_zero]
    exact h
  exact h'.comp_hasDerivAt 0 (unitaryRayCurve_hasDerivAt X z)

theorem bookUnitaryPivotOrbit_jet (i : Fin (n+1)) (X : K) (z : E) (hi : z i ≠ 0) :
    deriv (bookUnitaryPivotOrbit i X z) 0 =
      fderiv ℝ (bookDehomog i) z (ambientUnitaryGenerator X z) :=
  (bookUnitaryPivotOrbit_hasDerivAt i X z hi).deriv

theorem originalUnitary_moment_local_homogeneous (i : Fin (n+1)) (X : K) (z v : E) (hi : z i ≠ 0) :
    fderiv ℝ (rayHamiltonian (ambientUnitaryGenerator X)) z v =
      (bookAffineFSKernel (bookDehomog i z) (deriv (bookUnitaryPivotOrbit i X z) 0)
        (fderiv ℝ (bookDehomog i) z v)).im := by
  rw [bookUnitaryPivotOrbit_jet i X z hi]
  exact rayHamiltonian_actual_chart_FS i _ z v hi (ambientUnitaryGenerator_skew X)

#print axioms ambientUnitaryGenerator_skew
#print axioms unitaryRayCurve_hasDerivAt
#print axioms unitaryRayCurve_stays_in_pivot
#print axioms bookUnitaryPivotOrbit_hasDerivAt
#print axioms originalUnitary_moment_local_homogeneous
end CannasHarness.Smooth.Ch26HW20Hopf

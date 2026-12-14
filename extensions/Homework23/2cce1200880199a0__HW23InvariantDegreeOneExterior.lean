import CannasHarness.HW23NativeExteriorOneNatural

/-! HW23.1(b), degree one: the original smooth circle rotations
preserve the native exterior derivative in the same invariant germ
algebra. Invariance of the input is the literal 1(a) pullback equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]

local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def nativeCovectorExteriorSection (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ) : Sections IM M :=
  fun q => ι ℝ (w q).toLinearMap

omit [IsManifold IM ∞ M] in
theorem rotationCovector_eq_of_exterior
    (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ)
    (h : ∀ (z : Circle) (p : M), rotationPull IM M z p (nativeCovectorExteriorSection M w (z • p)) =
      nativeCovectorExteriorSection M w p) (z : Circle) :
    pullNativeCovector M (fun q : M => z • q) w = w := by
  funext p
  have hp := h z p
  simp only [rotationPull, nativeCovectorExteriorSection, ExteriorAlgebra.map_apply_ι] at hp
  have hv := (ExteriorAlgebra.ι_inj ℝ _ _).mp hp
  ext v
  exact congrArg (fun L : Module.Dual ℝ (TangentSpace IM p) => L v) hv

omit [MulAction Circle M] in
theorem nativeCovectorExterior_germ
    (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ)
    (hw : ContMDiff (IM).tangent IR ∞ (fun u : TangentBundle IM M => w u.1 u.2))
    (p : M) :
    nativeCovectorExteriorSection M w ∈ germAlgebra IM M p :=
  Algebra.subset_adjoin (Or.inr (Or.inr
    ⟨fun q => (w q).toLinearMap, Set.univ, by simp, hw.contMDiffOn, rfl⟩))

def nativeInvariantCovector
    (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ)
    (hw : ContMDiff (IM).tangent IR ∞ (fun u : TangentBundle IM M => w u.1 u.2))
    (h : ∀ (z : Circle) (p : M), rotationPull IM M z p (nativeCovectorExteriorSection M w (z • p)) =
      nativeCovectorExteriorSection M w p) : invariantForms IM M :=
  ⟨nativeCovectorExteriorSection M w,nativeCovectorExterior_germ M w hw,h⟩

theorem nativeInvariantCovector_degree
    (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ)
    (hw : ContMDiff (IM).tangent IR ∞ (fun u : TangentBundle IM M => w u.1 u.2))
    (h : ∀ (z : Circle) (p : M), rotationPull IM M z p (nativeCovectorExteriorSection M w (z • p)) =
      nativeCovectorExteriorSection M w p) :
    nativeInvariantCovector M w hw h ∈ formDegree IM M (invariantForms IM M) 1 := by
  intro p
  change ι ℝ (w p).toLinearMap ∈ ⋀[ℝ]^1 (Module.Dual ℝ (TangentSpace IM p))
  unfold exteriorPower
  rw [pow_one]
  exact ⟨(w p).toLinearMap,rfl⟩

variable [FiniteDimensional ℝ E]

theorem dOneNativeSection_rotation_invariant
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q))
    (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ)
    (hw : ContMDiff (IM).tangent IR ∞ (fun u : TangentBundle IM M => w u.1 u.2))
    (h : ∀ (z : Circle) (p : M), rotationPull IM M z p (nativeCovectorExteriorSection M w (z • p)) =
      nativeCovectorExteriorSection M w p) (z : Circle) (p : M) :
    rotationPull IM M z p (dOneNativeSection M w (z • p)) = dOneNativeSection M w p := by
  have hd := (dOneNativeAt_natural M (fun q : M => z • q) (hR z) w hw p).symm
  rw [rotationCovector_eq_of_exterior M w h z] at hd
  exact hd

def invariantExteriorOneDerivative
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q))
    (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ)
    (hw : ContMDiff (IM).tangent IR ∞ (fun u : TangentBundle IM M => w u.1 u.2))
    (h : ∀ (z : Circle) (p : M), rotationPull IM M z p (nativeCovectorExteriorSection M w (z • p)) =
      nativeCovectorExteriorSection M w p) : invariantForms IM M :=
  ⟨dOneNativeSection M w,dOneNativeSection_germ M w hw,dOneNativeSection_rotation_invariant M hR w hw h⟩

theorem invariantExteriorOneDerivative_degree
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q))
    (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ)
    (hw : ContMDiff (IM).tangent IR ∞ (fun u : TangentBundle IM M => w u.1 u.2))
    (h : ∀ (z : Circle) (p : M), rotationPull IM M z p (nativeCovectorExteriorSection M w (z • p)) =
      nativeCovectorExteriorSection M w p) :
    invariantExteriorOneDerivative M hR w hw h ∈ formDegree IM M (invariantForms IM M) 2 :=
  fun p => dOneNativeAt_degree M w p

#print axioms rotationCovector_eq_of_exterior
#print axioms nativeCovectorExterior_germ
#print axioms nativeInvariantCovector_degree
#print axioms dOneNativeSection_rotation_invariant
#print axioms invariantExteriorOneDerivative_degree

end CannasHarness.HW23

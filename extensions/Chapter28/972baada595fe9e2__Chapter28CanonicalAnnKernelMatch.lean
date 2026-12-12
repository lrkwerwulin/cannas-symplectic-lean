import CannasHarness.Chapter28CanonicalAnnKernelCurves
import CannasHarness.Chapter28ActualCouplingRadical
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Actual new quotient-kernel equality from native realized H curves,
split projection and literal original orbit/normal dimensions. This
is not a supplied vertical distribution or normal-form hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalAnnKernelMatch
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualBalancedKernelRange
open CannasHarness.Chapter28ActualCouplingRadical
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalAnnKernelCurves
/-- Exact finite-dimensional comparison, with the ambient native linear
structure fixed before specializing its dependent source. -/
theorem finite_submodules_eq_of_le_finrank {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (P Q : Submodule ℝ V)
    (hPQ : P ≤ Q) (hDim : Module.finrank ℝ P = Module.finrank ℝ Q) : P = Q :=
  Submodule.eq_of_le_of_finrank_eq hPQ hDim

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} {B : LinearMap.BilinForm ℝ E}
  (F : ActualOrbitLocalFactorization ψ p)
  (S : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (T : ActualTopologicalAssociatedTube ψ p C)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "N" => (S.W ⊔ S.T : Submodule ℝ E)
local notation "Fiber" => (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W
local notation "X" => D×Fiber

omit [IsTopologicalGroup G] [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- True quotient kernel has exactly original dim K, using actual
surjectivity and original orbit/normal dimension identities. -/
theorem annProjectionDifferential_kernel_finrank (R : UniformOrbitProduct T)
    (z : G×annProductOpen S hn C T) :
    Module.finrank ℝ (annProjectionDifferential S hn C T z).ker = Module.finrank ℝ K := by
  letI := tubeChartedSpace T
  letI : FiniteDimensional ℝ Fiber := (canonicalNormalFiberEquiv S hn).toLinearEquiv.symm.finiteDimensional
  letI : FiniteDimensional ℝ X := inferInstance
  let A : X →L[ℝ] E := annProjectionDifferential S hn C T z
  have hSurj : Function.Surjective A := annProductProjection_native_surjective S hn C T R z
  have hRank := LinearMap.finrank_range_add_finrank_ker («K» := ℝ) (V := X) (V₂ := E) A.toLinearMap
  have hRange : A.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  rw [hRange,finrank_top] at hRank
  have hProd := (annProductTangent S hn).toLinearEquiv.finrank_eq
  have hProdN : Module.finrank ℝ (D×N) = Module.finrank ℝ D + Module.finrank ℝ N := Module.finrank_prod
  have hProdX : Module.finrank ℝ X = Module.finrank ℝ D + Module.finrank ℝ N := hProd.trans hProdN
  rw [hProdX] at hRank
  have hNormal := Submodule.finrank_add_eq_of_isCompl («K» := ℝ) (V := E) (canonical_normal_complement S)
  let O : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1
  have hOrbit := LinearMap.finrank_range_add_finrank_ker («K» := ℝ) (V := D) (V₂ := E) O.toLinearMap
  change Module.finrank ℝ O.range + Module.finrank ℝ K = Module.finrank ℝ D at hOrbit
  change Module.finrank ℝ O.range + Module.finrank ℝ N = Module.finrank ℝ E at hNormal
  change Module.finrank ℝ E + Module.finrank ℝ A.ker = Module.finrank ℝ D + Module.finrank ℝ N at hRank
  change Module.finrank ℝ A.ker = Module.finrank ℝ K
  omega

/-- Actual realized full-H K range is contained in the actual native
new projection kernel, by differentiating genuine constant orbit curves. -/
theorem actualBalanced_range_le_annProjection_kernel (z : G×annProductOpen S hn C T) :
    (actualBalancedKernelLinear F S.W S.slice_invariant (annProductInclusion S hn C T z)).range ≤
      (annProjectionDifferential S hn C T z).ker := by
  intro u hu
  obtain ⟨b,rfl⟩ := hu
  exact annProjectionDifferential_balanced_zero F S hn C T b z

/-- EXACT actual range equals the native new projection kernel. The
reverse inclusion is proved by equal finite dimensions, not assumed. -/
theorem actualBalanced_range_eq_annProjection_kernel (R : UniformOrbitProduct T)
    (z : G×annProductOpen S hn C T) :
    (actualBalancedKernelLinear F S.W S.slice_invariant (annProductInclusion S hn C T z)).range =
      (annProjectionDifferential S hn C T z).ker := by
  letI : FiniteDimensional ℝ Fiber := (canonicalNormalFiberEquiv S hn).toLinearEquiv.symm.finiteDimensional
  letI : FiniteDimensional ℝ X := inferInstance
  let A : X →L[ℝ] E := annProjectionDifferential S hn C T z
  let P : Submodule ℝ X := A.ker
  change (actualBalancedKernelLinear F S.W S.slice_invariant (annProductInclusion S hn C T z)).range = P
  apply finite_submodules_eq_of_le_finrank (V := X)
    (actualBalancedKernelLinear F S.W S.slice_invariant (annProductInclusion S hn C T z)).range P
    (actualBalanced_range_le_annProjection_kernel F S hn C T z)
  exact (actualBalancedKernelLinear_range_finrank F S.W S.slice_invariant (annProductInclusion S hn C T z)).trans
    (annProjectionDifferential_kernel_finrank S hn C T R z).symm

/-- The genuinely constructed ambient coupling restricted to the true
new source has radical EXACTLY ker dπ, with original tensor preservation
and the actual canonical symplectic slice. -/
theorem canonicalAnnCoupling_radical_iff [IsMulCommutative G]
    (omega : M → LinearMap.BilinForm ℝ E) (hBp : omega p = B) (ha : B.IsAlt)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (R : UniformOrbitProduct T) (z : G×annProductOpen S hn C T) (u : X) :
    (∀ v : X, actualProductCouplingTwoForm S.W F B (annProductInclusion S hn C T z) ![u,v] = 0) ↔
      annProjectionDifferential S hn C T z u = 0 := by
  subst B
  rw [actualProductCouplingTwoForm_radical_range F S.W S.slice_invariant omega ha homega
    S.slice_nondegenerate (annProductInclusion S hn C T z) u,
    actualBalanced_range_eq_annProjection_kernel F S hn C T R z]
  rfl

end CannasHarness.Chapter28CanonicalAnnKernelMatch

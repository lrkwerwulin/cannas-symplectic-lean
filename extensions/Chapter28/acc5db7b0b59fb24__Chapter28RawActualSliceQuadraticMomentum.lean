import CannasHarness.Chapter28ActualSliceQuadraticMomentum
import CannasHarness.Chapter28RawCanonicalOrbitFiber

/-! Literal original compact-abelian Hamiltonian data constructs the
actual kernel patch and differentiated symplectic slice with its
positive-sign quadratic Hamiltonian coefficients. This is not a
closed minimal-coupling form or a nonlinear orbit normal-form theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawActualSliceQuadraticMomentum
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28NativeStabilizerTangentRealization
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28RawCanonicalOrbitFiber
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

/-- No subgroup atlas or model-equivalence witness is an input OR
output. The actual kernel patch, native differentiated slice and scalar
quadratic Hamiltonian coefficients are genuinely constructed. -/
theorem exists_raw_actual_kernel_slice_quadratic_momentum
    (ψ : SmoothAction D G E M) (p : M)
    (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt IE 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), omega p (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv IE 𝓘(ℝ,ℝ) (Hμ a) p v) :
    ∃ (R : ActualOrbitLocalFactorization ψ p) (S : ActualCanonicalOrbitFiber ψ p (omega p)),
      (∀ b : nativeOrbitKernel (ψ := ψ) (p := p),
        actualKernelStabilizerCurve R b 0 = 1 ∧
        ContMDiffAt 𝓘(ℝ,ℝ) ID ∞ (fun t ↦ (actualKernelStabilizerCurve R b t).val) 0 ∧
        mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ (actualKernelStabilizerCurve R b t).val) 0 (1 : ℝ) = b.val) ∧
      (∀ (b : nativeOrbitKernel (ψ := ψ) (p := p)) (w v : S.W),
        mfderiv 𝓘(ℝ,S.W) 𝓘(ℝ,ℝ) (fun x : S.W ↦ actualSliceQuadraticMomentum R (omega p) S.W x b) w v =
          omega p (actualKernelIsotropyDerivative R b w.val) v.val) ∧
      (∀ b : nativeOrbitKernel (ψ := ψ) (p := p),
        ContDiff ℝ ∞ (fun w : S.W ↦ actualSliceQuadraticMomentum R (omega p) S.W w b)) ∧
      actualSliceQuadraticMomentum R (omega p) S.W 0 = 0 := by
  obtain ⟨R⟩ := exists_actual_original_orbit_local_factorization ψ p
  obtain ⟨S⟩ := exists_raw_actual_canonical_orbit_fiber ψ p omega ha hn homega Hμ hdμ hinv hHam
  refine ⟨R,S,?_,?_,?_,actualSliceQuadraticMomentum_zero R (omega p) S.W⟩
  · intro b
    exact ⟨actualKernelStabilizerCurve_zero R b,actualKernelStabilizerCurve_smoothAt R b,
      actualKernelStabilizerCurve_native_jet R b⟩
  · intro b w v
    exact actualSliceQuadraticMomentum_native_hamiltonian R omega ha homega S.W S.slice_invariant b w v
  · intro b
    exact actualSliceQuadraticMomentum_smooth R (omega p) S.W S.slice_invariant b

end CannasHarness.Chapter28RawActualSliceQuadraticMomentum

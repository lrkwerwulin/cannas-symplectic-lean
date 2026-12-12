import CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice

/-! Actual quadratic Hamiltonian coefficients for the genuinely
DIFFERENTIATED native stabilizer slice. The sign is i_X omega=dH.
No Lie algebra structure on H, connection, associated minimal-coupling
form, or nonlinear orbit normal-form theorem is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice

section Quadratic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The positive-sign quadratic Hamiltonian of an infinitesimal
symplectic operator, using the unchanged actual bilinear form. -/
def positiveQuadraticMomentum (B : LinearMap.BilinForm ℝ E) (A : E →L[ℝ] E) (w : E) : ℝ :=
  (1/2 : ℝ) * B (A w) w

/-- Genuine scalar polynomial smoothness, not a formal moment-map type. -/
theorem positiveQuadraticMomentum_smooth (B : LinearMap.BilinForm ℝ E) (A : E →L[ℝ] E) :
    ContDiff ℝ ∞ (positiveQuadraticMomentum B A) :=
  contDiff_const.mul (((nativeBilinContinuous B).contDiff.comp A.contDiff).clm_apply contDiff_id)

/-- The actual full Fréchet derivative has precisely the POSITIVE
Hamiltonian sign i_(Aw) B=d(1/2 B(Aw,w)), proved from alternation and the
infinitesimal symplectic identity. -/
theorem positiveQuadraticMomentum_hasFDerivAt (B : LinearMap.BilinForm ℝ E)
    (ha : B.IsAlt) (A : E →L[ℝ] E)
    (hA : ∀ u v, B (A u) v + B u (A v) = 0) (w : E) :
    HasFDerivAt (positiveQuadraticMomentum B A) (nativeBilinContinuous B (A w)) w := by
  have hB := (nativeBilinContinuous B).hasFDerivAt_of_bilinear A.hasFDerivAt (hasFDerivAt_id w)
  convert! hB.const_smul (1/2 : ℝ) using 1
  ext v
  change B (A w) v = (1/2 : ℝ) * (B (A w) v + B (A v) w)
  have hSkew := ha.neg_eq w (A v)
  have hInf := hA w v
  linarith

end Quadratic

open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M}
  (F : ActualOrbitLocalFactorization ψ p)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)

/-- Actual kernel-dual quadratic coefficients of the unchanged original
native isotropy derivative, restricted to the actual invariant slice.
This is a concrete continuous linear functional of b, not a supplied
abstract momentum map witness. -/
def actualSliceQuadraticMomentum (B : LinearMap.BilinForm ℝ E)
    (W : Submodule ℝ E) (w : W) : K →L[ℝ] ℝ :=
  (1/2 : ℝ) • ((nativeBilinContinuous B).flip w.val).comp
    ((ContinuousLinearMap.apply ℝ E w.val).comp (actualKernelIsotropyDerivative F))

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem actualSliceQuadraticMomentum_actual (B : LinearMap.BilinForm ℝ E)
    (W : Submodule ℝ E) (w : W) (b : K) :
    actualSliceQuadraticMomentum F B W w b =
      (1/2 : ℝ) * B (actualKernelIsotropyDerivative F b w.val) w.val := rfl

/-- No hidden infinitesimal preservation hypothesis: the exact positive
quadratic Hamiltonian equation is derived from the ORIGINAL symplectic
action and the actual native invariant slice. -/
theorem actualSliceQuadraticMomentum_native_hamiltonian
    (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (W : Submodule ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
    (b : K) (w v : W) :
    mfderiv 𝓘(ℝ,W) 𝓘(ℝ,ℝ) (fun x : W ↦ actualSliceQuadraticMomentum F (omega p) W x b) w v =
      omega p (actualInfinitesimalSlice F W hW b w).val v.val := by
  let A := actualInfinitesimalSlice F W hW b
  let B := (omega p).restrict W
  have hAlt : B.IsAlt := fun w ↦ ha w.val
  have hA : ∀ u v : W, B (A u) v + B u (A v) = 0 := by
    intro u v
    exact actualKernelIsotropyDerivative_symplectic F omega homega b u.val v.val
  have hDer := positiveQuadraticMomentum_hasFDerivAt B hAlt A hA w
  have hFun : (fun x : W ↦ actualSliceQuadraticMomentum F (omega p) W x b) =
      positiveQuadraticMomentum B A := rfl
  rw [hFun,mfderiv_eq_fderiv,hDer.fderiv]
  rfl

/-- Native C∞ of every actual scalar quadratic Hamiltonian coefficient. -/
theorem actualSliceQuadraticMomentum_smooth (B : LinearMap.BilinForm ℝ E)
    (W : Submodule ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
    (b : K) : ContDiff ℝ ∞ (fun w : W ↦ actualSliceQuadraticMomentum F B W w b) :=
  positiveQuadraticMomentum_smooth (B.restrict W) (actualInfinitesimalSlice F W hW b)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Normalization of the genuine quadratic coefficient on the zero orbit. -/
theorem actualSliceQuadraticMomentum_zero (B : LinearMap.BilinForm ℝ E) (W : Submodule ℝ E) :
    actualSliceQuadraticMomentum F B W 0 = 0 := by
  ext b
  change (1/2 : ℝ) * B (actualKernelIsotropyDerivative F b (0 : E)) (0 : E) = 0
  simp only [map_zero,mul_zero]

end CannasHarness.Chapter28ActualSliceQuadraticMomentum

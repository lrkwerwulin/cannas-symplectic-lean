import CannasHarness.Chapter28ActualIsotropyKernelDerivative
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! The genuinely differentiated native isotropy is infinitesimally
symplectic and preserves each actual invariant slice. This is a derived
linear model ingredient, not an assumed Lie algebra representation or
an associated nonlinear symplectic form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice

section LinearCalculus
variable {E P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The same finite-dimensional bilinear form, with continuity derived
rather than supplied; literal evaluation is unchanged. -/
def nativeBilinContinuous (B : LinearMap.BilinForm ℝ E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap.comp B).toContinuousLinearMap

@[simp] theorem nativeBilinContinuous_apply (B : LinearMap.BilinForm ℝ E) (u v : E) :
    nativeBilinContinuous B u v = B u v := rfl

omit [FiniteDimensional ℝ E] in
/-- Differentiating a true preserving family yields the actual
infinitesimal symplectic equation, not an infinitesimal equation premise. -/
theorem derivative_preserving_family_symplectic (B : E →L[ℝ] E →L[ℝ] ℝ)
    (R : P → E →L[ℝ] E) (A : P →L[ℝ] (E →L[ℝ] E))
    (hD : HasFDerivAt R A 0) (h0 : R 0 = ContinuousLinearMap.id ℝ E)
    (hB : ∀ x u v, B (R x u) (R x v) = B u v) (b : P) (u v : E) :
    B (A b u) v + B u (A b v) = 0 := by
  have hDu := (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp 0 hD
  have hDv := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp 0 hD
  have hBilin := B.hasFDerivAt_of_bilinear hDu hDv
  have hc : (fun x ↦ B (R x u) (R x v)) = fun _ : P ↦ B u v := funext fun x ↦ hB x u v
  have hJet := hBilin.fderiv
  change fderiv ℝ (fun x ↦ B (R x u) (R x v)) 0 = _ at hJet
  have hZero : fderiv ℝ (fun _ : P ↦ B u v) 0 = 0 :=
    (hasFDerivAt_const (B u v) (0 : P)).fderiv
  rw [hc,hZero] at hJet
  have hb := congrArg (fun L : P →L[ℝ] ℝ ↦ L b) hJet
  change 0 = B (R 0 u) (A b v) + B (A b u) (R 0 v) at hb
  rw [h0,ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply] at hb
  linarith

end LinearCalculus

open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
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

/-- The ACTUAL original native isotropy derivative satisfies the
infinitesimal symplectic equation, derived from original symplectic
preservation at p and its actual stabilizer property. -/
theorem actualKernelIsotropyDerivative_symplectic
    (omega : M → LinearMap.BilinForm ℝ E)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (b : K) (u v : E) :
    omega p (actualKernelIsotropyDerivative F b u) v +
      omega p u (actualKernelIsotropyDerivative F b v) = 0 := by
  apply derivative_preserving_family_symplectic (nativeBilinContinuous (omega p))
    (actualKernelIsotropyOperators F) (actualKernelIsotropyDerivative F)
    (actualKernelIsotropyDerivative_hasFDerivAt F) (actualKernelIsotropyOperators_zero F) _ b u v
  intro x a c
  let h := actualKernelStabilizerPatch F x
  have hp : ψ.action h.val p = p := h.property
  have hh := homega h.val a c
  rw [hp] at hh
  exact hh

/-- Any actual full-H invariant slice is preserved by the actual
native infinitesimal operators. The auxiliary linear projection is
constructed internally and removed from the conclusion. -/
theorem actualKernelIsotropyDerivative_preserves_slice (W : Submodule ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
    (b : K) (w : W) : actualKernelIsotropyDerivative F b w.val ∈ W := by
  obtain ⟨V,hV⟩ := W.exists_isCompl
  let Q : E →L[ℝ] E := (W.projection V hV).toContinuousLinearMap
  let f : K → E := fun x ↦ actualKernelIsotropyOperators F x w.val
  let A : K →L[ℝ] E := (ContinuousLinearMap.apply ℝ E w.val).comp (actualKernelIsotropyDerivative F)
  have hf : HasFDerivAt f A 0 := actualKernelIsotropyDerivative_apply_hasFDerivAt F w.val
  have hQf : (Q ∘ f) = f := by
    funext x
    exact Submodule.projection_apply_of_mem_left hV (hW (actualKernelStabilizerPatch F x) w)
  have hJets : Q.comp A = A := by
    have hh := (Q.hasFDerivAt.comp 0 hf).fderiv
    rw [hQf,hf.fderiv] at hh
    exact hh.symm
  have hEq : Q (A b) = A b := congrArg (fun L : K →L[ℝ] E ↦ L b) hJets
  have hMem : Q (A b) ∈ W := Submodule.projection_apply_mem hV (A b)
  rw [hEq] at hMem
  exact hMem

/-- The actual infinitesimal slice operator, without an assumed
stabilizer Lie algebra or a supplied derivative matching witness. -/
def actualInfinitesimalSlice (W : Submodule ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
    (b : K) : W →L[ℝ] W :=
  { toLinearMap := (actualKernelIsotropyDerivative F b).toLinearMap.restrict
      (fun w hw ↦ actualKernelIsotropyDerivative_preserves_slice F W hW b ⟨w,hw⟩)
    cont := by
      exact (actualKernelIsotropyDerivative F b).continuous.comp W.subtypeL.continuous |>.subtype_mk _ }

theorem actualInfinitesimalSlice_actual (W : Submodule ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
    (b : K) (w : W) : (actualInfinitesimalSlice F W hW b w).val =
      actualKernelIsotropyDerivative F b w.val := rfl

end CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice

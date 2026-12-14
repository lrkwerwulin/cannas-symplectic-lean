import CannasHarness.Chapter28ActualOriginalFullStabilizerHaarComplement
import CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualUnmarkedStabilizerSymplecticJet
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarComplement
open CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iɢ" => 𝓘(ℝ,D)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- An actual full-stabilizer invariant slice in the original tangent
space. Its ambient complement is exactly the kernel of the full-H
Haar retraction. The invariant subspace and restricted form are not
supplied independently. -/
structure ActualOriginalFullHaarSymplecticSlice
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M) where
  priorProjection : E →L[ℝ] actualOriginalFullHaarOrbitRange ψ p
  prior_projection_retracts : ∀ u : actualOriginalFullHaarOrbitRange ψ p, priorProjection u.val = u
  V : Submodule ℝ E
  actual_haar_kernel : V = (actualOriginalFullHaarOrbitProjection ψ p priorProjection).ker
  ambient_complement : IsCompl (actualOriginalFullHaarOrbitRange ψ p) V
  ambient_invariant : ∀ (h : ψ.stabilizer p) (x : V),
    actualUnmarkedFullStabilizerDerivative ψ p h x.val ∈ V
  W : Submodule ℝ E
  actual_slice : W = actualSymplecticSliceSubspace (actualNativeOrbitBilinear Ω.form p)
    (actualOriginalFullHaarOrbitRange ψ p) V
  orbit_slice_split : actualOriginalFullHaarOrbitRange ψ p ⊔ W =
    Submodule.orthogonalBilin (actualNativeOrbitBilinear Ω.form p) (actualOriginalFullHaarOrbitRange ψ p)
  orbit_slice_disjoint : Disjoint (actualOriginalFullHaarOrbitRange ψ p) W
  slice_form_nondegenerate : ((actualNativeOrbitBilinear Ω.form p).restrict W).Nondegenerate
  slice_invariant : ∀ (h : ψ.stabilizer p) (w : W),
    actualUnmarkedFullStabilizerDerivative ψ p h w.val ∈ W

/-- The actual isotropy and the actual whole original symplectic form
give this invariant nondegenerate slice. Only the original action,
point and Hamiltonian hypotheses are inputs. -/
theorem exists_actualOriginalFullHaarSymplecticSlice
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω) :
    Nonempty (ActualOriginalFullHaarSymplecticSlice ψ p Ω) := by
  let U := actualOriginalFullHaarOrbitRange ψ p
  let β := actualNativeOrbitBilinear Ω.form p
  let J := actualUnmarkedFullStabilizerDerivative ψ p
  obtain ⟨P,hP,-,-,hV,hVI⟩ := exists_actualOriginalFullHaarOrbitComplement ψ p
  let V := (actualOriginalFullHaarOrbitProjection ψ p P).ker
  let W := actualSymplecticSliceSubspace β U V
  have hIso : U ≤ Submodule.orthogonalBilin β U :=
    actualOriginalNativeOrbit_isotropic ψ Ω μ hμ p
  have hβN : β.Nondegenerate := actualNativeOrbitBilinear_nondegenerate Ω p
  have hβR : β.IsRefl := (actualNativeOrbitBilinear_alt Ω.form p).isRefl
  have hB (h : ψ.stabilizer p) (u v : E) : β (J h u) (J h v) = β u v :=
    actualUnmarkedStabilizerDerivative_preserves_form ψ p Ω hω h u v
  have hFix (h : ψ.stabilizer p) (x : E) (hx : x ∈ U) : J h x = x :=
    actualUnmarkedStabilizerDerivative_fixes_orbit_range ψ p h x hx
  obtain ⟨hSplit,hDis⟩ := actualSymplecticSliceSubspace_split β U V hV hIso
  have hND : (β.restrict W).Nondegenerate :=
    actualSymplecticSliceSubspace_nondegenerate β hβN hβR U V hV hIso
  have hW (h : ψ.stabilizer p) (w : W) : J h w.val ∈ W :=
    actualSymplecticSliceSubspace_invariant β U V (J h) (hB h) (hFix h)
      (fun x hx ↦ hVI h ⟨x,hx⟩) w.property
  exact ⟨⟨P,hP,V,rfl,hV,hVI,W,rfl,hSplit,hDis,hND,hW⟩⟩

/-- This representation is exactly the restriction of the original
native derivative to the constructed true slice. -/
def actualOriginalFullHaarSliceRep
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) : ψ.stabilizer p →* (S.W ≃L[ℝ] S.W) :=
  actualRestrictedLinearNormalRep (actualUnmarkedFullStabilizerDerivative ψ p) S.W S.slice_invariant

theorem actualOriginalFullHaarSliceRep_apply
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (h : ψ.stabilizer p) (w : S.W) :
    (actualOriginalFullHaarSliceRep ψ p Ω S h w).val = mfderiv Iₘ Iₘ (ψ.action h.val) p w.val := rfl

theorem actualOriginalFullHaarSliceRep_continuous
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) :
    Continuous (fun h : ψ.stabilizer p ↦ (actualOriginalFullHaarSliceRep ψ p Ω S h).toContinuousLinearMap) :=
  actualRestrictedLinearNormalRep_continuous (actualUnmarkedFullStabilizerDerivative ψ p)
    S.W S.slice_invariant (actualUnmarkedFullStabilizerDerivative_operator_continuous ψ p)

theorem actualOriginalFullHaarSliceRep_preserves
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω)
    (h : ψ.stabilizer p) (u v : S.W) :
    ((actualNativeOrbitBilinear Ω.form p).restrict S.W) (actualOriginalFullHaarSliceRep ψ p Ω S h u)
        (actualOriginalFullHaarSliceRep ψ p Ω S h v) =
      ((actualNativeOrbitBilinear Ω.form p).restrict S.W) u v :=
  actualUnmarkedStabilizerDerivative_preserves_form ψ p Ω hω h u.val v.val

#print axioms exists_actualOriginalFullHaarSymplecticSlice
#print axioms actualOriginalFullHaarSliceRep_apply
#print axioms actualOriginalFullHaarSliceRep_continuous
#print axioms actualOriginalFullHaarSliceRep_preserves
end CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice

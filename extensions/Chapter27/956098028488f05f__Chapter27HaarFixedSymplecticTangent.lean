import CannasHarness.Chapter27ActualFixedLocusCoordinates
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HaarFixedTangent
open Ch27MorseFixed
open CannasHarness.Chapter28CompactFixedTangentAverage
section Linear
variable {G : Type} {E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local instance parameterMeasurable : MeasurableSpace G := borel G
local instance parameterBorel : BorelSpace G := ⟨rfl⟩

/-- The ACTUAL normalized Haar projection of the original representation.
It is not an abstract projection onto a supplied invariant summand. -/
def haarFixedProjection (R : G →* (E ≃L[ℝ] E)) (v : E) : E :=
  ∫ g, R g v ∂(compactProbabilityHaar (G := G))

omit [CompleteSpace E] in
/-- Genuine whole-group fixation of the actual averaged vector. -/
theorem haarFixedProjection_mem (R : G →* (E ≃L[ℝ] E)) (v : E) :
    haarFixedProjection R v ∈ fixedVectorSubspace R := by
  intro g
  change R g (∫ a, R a v ∂(compactProbabilityHaar (G := G))) =
    ∫ a, R a v ∂(compactProbabilityHaar (G := G))
  rw [← (R g).integral_comp_comm]
  have hprod : (fun a : G => R g (R a v)) = fun a : G => R (g*a) v := by
    funext a
    rw [map_mul]
    rfl
  rw [hprod]
  exact integral_mul_left_eq_self (μ := compactProbabilityHaar (G := G)) (fun a : G => R a v) g

/-- The actual Haar projection fixes every genuinely fixed vector. -/
theorem haarFixedProjection_of_fixed (R : G →* (E ≃L[ℝ] E))
    (v : E) (hv : v ∈ fixedVectorSubspace R) : haarFixedProjection R v = v := by
  unfold haarFixedProjection
  have hf : (fun g : G => R g v) = fun _ : G => v := funext hv
  rw [hf]
  simp

/-- Actual continuous covector v ↦ A(u,v), from the native alternating form. -/
def leftCovector (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u : E) : E →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm (A.curryLeft u)

omit [CompleteSpace E] in
theorem leftCovector_apply (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    leftCovector A u v = A ![u,v] := by
  let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact congrArg (fun T : E [⋀^Fin 1]→L[ℝ] ℝ => T ![v]) (e.apply_symm_apply (A.curryLeft u))

/-- Symplectic orthogonality to the actual averaged vector is exactly
orthogonality to the original vector, for a true fixed first argument.
Haar normalization and actual operator integral commutation are proved. -/
theorem pairing_haarFixedProjection (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (A : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hA : ∀ g u v, A ![R g u,R g v] = A ![u,v])
    (u : E) (hu : u ∈ fixedVectorSubspace R) (v : E) :
    A ![u,haarFixedProjection R v] = A ![u,v] := by
  have hi : Integrable (fun g : G => R g v) (compactProbabilityHaar (G := G)) :=
    (hR.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpair (g : G) : leftCovector A u (R g v) = A ![u,v] := by
    rw [leftCovector_apply]
    have h := hA g u v
    rwa [hu g] at h
  calc
    A ![u,haarFixedProjection R v] = leftCovector A u (haarFixedProjection R v) :=
      (leftCovector_apply A u _).symm
    _ = ∫ g, leftCovector A u (R g v) ∂(compactProbabilityHaar (G := G)) :=
      ((leftCovector A u).integral_comp_comm hi).symm
    _ = A ![u,v] := by simp_rw [hpair]; simp

/-- A genuine symplectic compact representation has symplectic ACTUAL
fixed tangent space. No compatible J, polar operator, nondegenerate
restriction or projection witness is assumed. -/
theorem fixedRestriction_nondegenerate (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (A : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hA : ∀ g u v, A ![R g u,R g v] = A ![u,v])
    (hND : ∀ u : E, (∀ v : E, A ![u,v] = 0) → u = 0)
    (u : fixedVectorSubspace R)
    (hu : ∀ v : fixedVectorSubspace R, A ![(u : E),(v : E)] = 0) : u = 0 := by
  apply Subtype.ext
  apply hND u
  intro v
  exact (pairing_haarFixedProjection R hR A hA u u.2 v).symm.trans
    (hu ⟨haarFixedProjection R v,haarFixedProjection_mem R v⟩)

/-- Actual continuous linear Haar projection, on the ORIGINAL normed
space; finite-dimensional continuity is proved from the genuine integral. -/
def haarFixedProjectionCLM [FiniteDimensional ℝ E]
    (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap)) :
    E →L[ℝ] fixedVectorSubspace R := by
  have hi (v : E) : Integrable (fun g : G => R g v) (compactProbabilityHaar (G := G)) :=
    (hR.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : E →ₗ[ℝ] fixedVectorSubspace R := {
    toFun := fun v => ⟨haarFixedProjection R v,haarFixedProjection_mem R v⟩
    map_add' := fun u v => by
      apply Subtype.ext
      change (∫ g, R g (u+v) ∂(compactProbabilityHaar (G := G))) = _
      simp_rw [map_add]
      exact integral_add (hi u) (hi v)
    map_smul' := fun a v => by
      apply Subtype.ext
      change (∫ g, R g (a • v) ∂(compactProbabilityHaar (G := G))) = _
      simp_rw [map_smul]
      exact integral_smul a _ }
  exact L.toContinuousLinearMap

/-- The actual linear projection restricts to the identity on the actual
fixed subspace, so it is a true continuous left inverse of inclusion. -/
theorem haarFixedProjectionCLM_fixed [FiniteDimensional ℝ E]
    (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (v : fixedVectorSubspace R) : haarFixedProjectionCLM R hR v = v :=
  Subtype.ext (haarFixedProjection_of_fixed R v v.2)
end Linear

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The ORIGINAL preserved form induces an invariant native tangent
representation at an actual fixed point, by evaluating its real pullback. -/
theorem original_fixed_tangent_preserves (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (p : M) (hp : ∀ g, ψ.action g p = p) (g : G) (u v : E) :
    (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p)
      ![fixedTangentRepresentation ψ p hp g u,fixedTangentRepresentation ψ p hp g v] =
      (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p) ![u,v] := by
  have h := congrArg (fun F : Form E M 2 =>
    (show E [⋀^Fin 2]→L[ℝ] ℝ from F p) ![u,v]) (hψ g)
  change (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (ψ.action g p))
    (fun i => (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p) (![u,v] i)) = _ at h
  have hbase := congrArg (fun q : M => (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form q)) (hp g)
  rw [hbase] at h
  apply Eq.trans _ h
  apply congrArg (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p)
  funext i
  fin_cases i <;> rfl

/-- The actual ORIGINAL native common-fixed tangent space is symplectic.
This is the linear nondegeneracy part, not a claim that a global smooth
fixed-submanifold atlas has already been constructed. -/
theorem original_fixed_tangent_nondegenerate (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (p : M) (hp : ∀ g, ψ.action g p = p)
    (u : fixedVectorSubspace (fixedTangentRepresentation ψ p hp))
    (hu : ∀ v : fixedVectorSubspace (fixedTangentRepresentation ψ p hp),
      (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p) ![(u : E),(v : E)] = 0) : u = 0 :=
  fixedRestriction_nondegenerate (fixedTangentRepresentation ψ p hp)
    (fixedTangentRepresentation_contMDiff ψ p hp).continuous
    (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p)
    (original_fixed_tangent_preserves ψ w hψ p hp)
    (w.isSymplectic.2.2 p) u hu
end Original
#print axioms haarFixedProjection_mem
#print axioms haarFixedProjection_of_fixed
#print axioms leftCovector_apply
#print axioms pairing_haarFixedProjection
#print axioms fixedRestriction_nondegenerate
#print axioms haarFixedProjectionCLM
#print axioms haarFixedProjectionCLM_fixed
#print axioms original_fixed_tangent_preserves
#print axioms original_fixed_tangent_nondegenerate
end CannasHarness.Smooth.Ch27HaarFixedTangent

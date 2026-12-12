import CannasHarness.Chapter28RawInvariantOrbitPrimitive
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold Interval
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06NativeHomotopyCharts
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28ActualRelativeHomotopyCandidate
open CannasHarness.Chapter28RadialActionNativeDerivatives
open CannasHarness.Chapter28ActualRelativeCandidateInvariance
open CannasHarness.Chapter28ActualRelativeLiftBasic
open CannasHarness.Chapter28FlatActualOrbitHomotopy
open CannasHarness.Chapter28FlatOrbitIntegralInvariance
open CannasHarness.Chapter28ActualFlatRelativePrimitive
open CannasHarness.Chapter28OriginalTubeRelativePrimitive
open CannasHarness.Chapter28InvariantOriginalOrbitPrimitive
open CannasHarness.Chapter28RawInvariantOrbitPrimitive
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (P : ActualRadialOrbitTube ψ p C)

-- 1. Actual action/radial identity is valid even at outside-window times.
example (t : ℝ) (a : G) (q : TubeQuotient P.tube) :
    radialMap P.tube t (quotientAction P.tube a q) = quotientAction P.tube a (radialMap P.tube t q) :=
  radialMap_alltime_G_equivariant P.tube t a q

-- 2. Full-H source map and literal quotient relation, no H-Lie-atlas premise.
example (h : ↥(ψ.stabilizer p)) (z : G × normalOpen P.tube) :
    tubeProjection P.tube (nativeAssociatedMap P.tube h z) = tubeProjection P.tube z :=
  nativeAssociatedMap_projection P.tube h z

-- 3. The named flat primitive is the actual intrinsic integral, not an existential placeholder.
example (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ) (q : TubeQuotient P.tube) :
    letI := tubeChartedSpace P.tube
    flatOrbitIntegral P beta q = ∫ t in (0 : ℝ)..1, nativeIntegrand (E := E) (flatOrbitHomotopy P) beta q t := rfl

-- 12. Lifted primitive annihilates the actual native vertical kernel, no abstract vertical-space witness.
example (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (z : G × normalOpen P.tube) (v : D × N)
    (hv : letI := tubeChartedSpace P.tube;
      (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) 𝓘(ℝ,E) (tubeProjection P.tube) z : (D × N) →L[ℝ] E) v = 0) :
    flatPrimitiveLift P beta z ![v] = 0 := flatPrimitiveLift_vertical P beta z v hv

section SmoothAction
variable [LieGroup 𝓘(ℝ,D) ∞ G]
-- 4. Actual G-invariance of the original-timing candidate, without assuming its regularity/exactness.
example (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ) (hInv : ActualActionInvariantTwo P beta)
    (a : G) (q : TubeQuotient P.tube) :
    oneFormPullback (nativeActionDifferential P.tube a q)
      (relativeCandidate P.tube beta (quotientAction P.tube a q)) = relativeCandidate P.tube beta q :=
  relativeCandidate_action_pullback P beta hInv a q

-- 5. All-real native joint smoothness of the separately named flat actual contraction.
example : letI := tubeChartedSpace P.tube
    ContMDiff ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E) ∞ (flatOrbitHomotopy P) := flatOrbitHomotopy_smooth P

-- 6. Every element of the actual FULL stabilizer, not merely identity component, preserves the native lifted integral.
example (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ↥(ψ.stabilizer p)) (z : G × normalOpen P.tube) (v : D × N) :
    flatPrimitiveLift P beta (nativeAssociatedMap P.tube h z) ![nativeAssociatedDifferential P.tube h z v] =
      flatPrimitiveLift P beta z ![v] := flatPrimitiveLift_full_H_invariant P beta h z v

-- 7. The complete ambient one-form fibre vanishes on the actual original orbit.
example (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (q : TubeQuotient P.tube) (hq : q ∈ zeroOrbit P.tube) : flatOrbitIntegral P beta q = 0 :=
  flatOrbitIntegral_zero_on_orbit P beta q hq

section NativeForms
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
-- 8. No primitive/variation identity input: actual native dα=β from the literal retraction pullback alone.
example (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hw : letI := tubeChartedSpace P.tube; Form.IsSmoothOn beta univ)
    (hc : letI := tubeChartedSpace P.tube; ∀ q, Form.exteriorDerivative beta q = 0)
    (h0 : letI := tubeChartedSpace P.tube; Form.pullback (E := E) (radialMap P.tube 0) beta = 0) :
    letI := tubeChartedSpace P.tube
    Form.IsSmoothOn (flatOrbitIntegral P beta) univ ∧
      ∀ q, Form.exteriorDerivative (flatOrbitIntegral P beta) q = beta q :=
  ⟨flatOrbitIntegral_smoothOn P beta hw,flatOrbitIntegral_exterior P beta hw hc h0⟩

variable (eta : SymplecticForm E M)
    (hPreserve : ∀ (a : G) (x : M) (u v : E),
      eta.form (ψ.action a x) ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), Form.eval₂ eta.form p (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p v)

-- 9. ACTUAL original η, no β, orbit-zero restriction or primitive supplied.
example : letI := tubeChartedSpace P.tube
    Form.IsSmoothOn (flatOrbitIntegral P (actualTubeOriginalForm P eta)) univ ∧
      ∀ q, Form.exteriorDerivative (flatOrbitIntegral P (actualTubeOriginalForm P eta)) q =
        actualTubeOriginalForm P eta q := by
  have h := original_form_actual_relative_primitive P eta (fun g u v ↦ hPreserve g p u v) Hμ hdμ hinv hHam
  exact ⟨h.1,h.2.1⟩

-- 10. Whole-neighborhood original preservation discharges actual quotient invariance (not only preservation at p).
example (a : G) (q : TubeQuotient P.tube) :
    oneFormPullback (nativeActionDifferential P.tube a q)
      (flatOrbitIntegral P (actualTubeOriginalForm P eta) (quotientAction P.tube a q)) =
      flatOrbitIntegral P (actualTubeOriginalForm P eta) q := original_flat_primitive_invariant P eta hPreserve a q
end NativeForms
end SmoothAction

section RawOriginalGeometry
variable {D₀ E₀ G₀ : Type}
  [NormedAddCommGroup D₀] [NormedSpace ℝ D₀] [FiniteDimensional ℝ D₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [Group G₀] [TopologicalSpace G₀] [ChartedSpace D₀ G₀]
  [LieGroup 𝓘(ℝ,D₀) ∞ G₀] [IsTopologicalGroup G₀] [CompactSpace G₀] [IsMulCommutative G₀]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀] [IsManifold 𝓘(ℝ,E₀) ∞ M₀] [T2Space M₀]
-- 11. RAW input, no C/P/normal-domain/quotient-atlas/primitive/homotopy/model witnesses.
example (ψ₀ : SmoothAction D₀ G₀ E₀ M₀) (p₀ : M₀) (eta₀ : SymplecticForm E₀ M₀)
    (hPreserve₀ : ∀ (a : G₀) (x : M₀) (u v : E₀),
      eta₀.form (ψ₀.action a x) ![mfderiv 𝓘(ℝ,E₀) 𝓘(ℝ,E₀) (ψ₀.action a) x u,mfderiv 𝓘(ℝ,E₀) 𝓘(ℝ,E₀) (ψ₀.action a) x v] = eta₀.form x ![u,v])
    (Hμ₀ : D₀ → M₀ → ℝ) (hdμ₀ : ∀ a, MDifferentiableAt 𝓘(ℝ,E₀) 𝓘(ℝ,ℝ) (Hμ₀ a) p₀)
    (hinv₀ : ∀ a (g : G₀), Hμ₀ a (ψ₀.action g p₀) = Hμ₀ a p₀)
    (hHam₀ : ∀ (a : D₀) (v : E₀), Form.eval₂ eta₀.form p₀ (mfderiv 𝓘(ℝ,D₀) 𝓘(ℝ,E₀) (fun g : G₀ ↦ ψ₀.action g p₀) 1 a) v =
      mfderiv 𝓘(ℝ,E₀) 𝓘(ℝ,ℝ) (Hμ₀ a) p₀ v) :
    let L₀ := (mfderiv 𝓘(ℝ,D₀) 𝓘(ℝ,E₀) (fun g : G₀ ↦ ψ₀.action g p₀) 1).range
    ∃ (N₀ : Submodule ℝ E₀) (C₀ : ActualStabilizerTransverseChart ψ₀ p₀ L₀ N₀)
      (P₀ : ActualRadialOrbitTube ψ₀ p₀ C₀),
      letI := tubeChartedSpace P₀.tube
      let alpha₀ := flatOrbitIntegral P₀ (actualTubeOriginalForm P₀ eta₀)
      Form.IsSmoothOn alpha₀ univ ∧
      (∀ q, Form.exteriorDerivative alpha₀ q = actualTubeOriginalForm P₀ eta₀ q) ∧
      (∀ q ∈ zeroOrbit P₀.tube, alpha₀ q = 0) ∧
      (∀ (a : G₀) (q : TubeQuotient P₀.tube),
        oneFormPullback (nativeActionDifferential P₀.tube a q) (alpha₀ (quotientAction P₀.tube a q)) = alpha₀ q) :=
  exists_raw_original_invariant_relative_primitive ψ₀ p₀ eta₀ hPreserve₀ Hμ₀ hdμ₀ hinv₀ hHam₀
end RawOriginalGeometry

#print axioms CannasHarness.Chapter28ActualFlatRelativePrimitive.actual_endpoint_horizontal
#print axioms CannasHarness.Chapter28ActualFlatRelativePrimitive.flatOrbitIntegral_smoothOn
#print axioms CannasHarness.Chapter28ActualFlatRelativePrimitive.flatOrbitIntegral_exterior
#print axioms CannasHarness.Chapter28ActualFlatRelativePrimitive.flatOrbitIntegral_zero_on_orbit
#print axioms CannasHarness.Chapter28ActualRelativeCandidateInvariance.linearEquiv_intervalIntegral_comm
#print axioms CannasHarness.Chapter28ActualRelativeCandidateInvariance.oneFormPullback_actual
#print axioms CannasHarness.Chapter28ActualRelativeCandidateInvariance.oneFormPullback_eval
#print axioms CannasHarness.Chapter28ActualRelativeCandidateInvariance.relativeIntegrand_eval
#print axioms CannasHarness.Chapter28ActualRelativeCandidateInvariance.relativeIntegrand_action_pullback
#print axioms CannasHarness.Chapter28ActualRelativeCandidateInvariance.relativeCandidate_action_pullback
#print axioms CannasHarness.Chapter28ActualRelativeCandidateInvariance.relativeCandidate_invariant_eval
#print axioms CannasHarness.Chapter28ActualRelativeLiftBasic.normalLinearMap_actual
#print axioms CannasHarness.Chapter28ActualRelativeLiftBasic.nativeAssociatedMap_smooth
#print axioms CannasHarness.Chapter28ActualRelativeLiftBasic.nativeAssociatedMap_projection
#print axioms CannasHarness.Chapter28ActualRelativeLiftBasic.nativeAssociatedDifferential_projection
#print axioms CannasHarness.Chapter28ActualRelativeLiftBasic.liftedCandidate_full_H_invariant
#print axioms CannasHarness.Chapter28FlatActualOrbitHomotopy.flatOrbit_clock_valid
#print axioms CannasHarness.Chapter28FlatActualOrbitHomotopy.flatOrbitHomotopy_smooth
#print axioms CannasHarness.Chapter28FlatActualOrbitHomotopy.flatOrbitHomotopy_zero
#print axioms CannasHarness.Chapter28FlatActualOrbitHomotopy.flatOrbitHomotopy_one
#print axioms CannasHarness.Chapter28FlatActualOrbitHomotopy.flatOrbitHomotopy_relative
#print axioms CannasHarness.Chapter28FlatActualOrbitHomotopy.flatOrbitHomotopy_equivariant
#print axioms CannasHarness.Chapter28FlatOrbitIntegralInvariance.nativeTimeColumn_slice
#print axioms CannasHarness.Chapter28FlatOrbitIntegralInvariance.nativeSpaceColumn_slice
#print axioms CannasHarness.Chapter28FlatOrbitIntegralInvariance.nativeTimeColumn_equivariant
#print axioms CannasHarness.Chapter28FlatOrbitIntegralInvariance.nativeSpaceColumn_equivariant
#print axioms CannasHarness.Chapter28FlatOrbitIntegralInvariance.nativeIntegrand_eval
#print axioms CannasHarness.Chapter28FlatOrbitIntegralInvariance.nativeIntegrand_action_pullback
#print axioms CannasHarness.Chapter28FlatOrbitIntegralInvariance.nativePrimitive_action_pullback
#print axioms CannasHarness.Chapter28FlatOrbitIntegralInvariance.flatOrbitIntegral_action_pullback
#print axioms CannasHarness.Chapter28InvariantOriginalOrbitPrimitive.actualTubeOriginalMap_action_derivative
#print axioms CannasHarness.Chapter28InvariantOriginalOrbitPrimitive.flatPrimitiveLift_vertical
#print axioms CannasHarness.Chapter28InvariantOriginalOrbitPrimitive.flatPrimitiveLift_full_H_invariant
#print axioms CannasHarness.Chapter28InvariantOriginalOrbitPrimitive.actualTubeOriginalForm_invariant
#print axioms CannasHarness.Chapter28InvariantOriginalOrbitPrimitive.original_flat_primitive_invariant
#print axioms CannasHarness.Chapter28OriginalTubeRelativePrimitive.native_heterogeneous_pullback_comp
#print axioms CannasHarness.Chapter28OriginalTubeRelativePrimitive.native_heterogeneous_pullback_smooth
#print axioms CannasHarness.Chapter28OriginalTubeRelativePrimitive.actualTubeOriginalMap_smooth
#print axioms CannasHarness.Chapter28OriginalTubeRelativePrimitive.actualTubeOriginalForm_smooth
#print axioms CannasHarness.Chapter28OriginalTubeRelativePrimitive.actualTubeOriginalForm_closed
#print axioms CannasHarness.Chapter28OriginalTubeRelativePrimitive.actualTubeOriginalForm_zero_retraction
#print axioms CannasHarness.Chapter28OriginalTubeRelativePrimitive.original_form_actual_relative_primitive
#print axioms CannasHarness.Chapter28RadialActionNativeDerivatives.radialMap_alltime_G_equivariant
#print axioms CannasHarness.Chapter28RadialActionNativeDerivatives.nativeActionDifferential_actual
#print axioms CannasHarness.Chapter28RadialActionNativeDerivatives.radialVelocity_equivariant
#print axioms CannasHarness.Chapter28RadialActionNativeDerivatives.radialSpatialDifferential_equivariant
#print axioms CannasHarness.Chapter28RawInvariantOrbitPrimitive.exists_raw_original_invariant_relative_primitive

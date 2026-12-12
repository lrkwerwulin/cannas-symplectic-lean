import CannasHarness.Chapter28CanonicalModelLeftG
import CannasHarness.Chapter28OriginalTubeSymplecticPullback
import CannasHarness.Chapter28InvariantOriginalOrbitPrimitive
import CannasHarness.Chapter07RelativeMoserFieldSmooth

/-! TWO genuine invariant symplectic forms on the SAME actual radial
orbit tube and the actually constructed invariant relative primitive
of ORIGINAL pullback minus canonical model. No matching, primitive,
inverse field or invariance witness is supplied. No flow is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold Interval
namespace CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07OriginalRelativePrimitive
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28RadialActionNativeDerivatives
open CannasHarness.Chapter28ActualRelativeCandidateInvariance
open CannasHarness.Chapter28FlatActualOrbitHomotopy
open CannasHarness.Chapter28FlatOrbitIntegralInvariance
open CannasHarness.Chapter28ActualFlatRelativePrimitive
open CannasHarness.Chapter28OriginalTubeRelativePrimitive
open CannasHarness.Chapter28InvariantOriginalOrbitPrimitive
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28CanonicalAssociatedSymplecticModel
open CannasHarness.Chapter28CanonicalModelLeftG
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
open CannasHarness.Chapter28OriginalTubeSymplecticPullback
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (P : ActualRadialOrbitTube ψ p C)
local notation "IE" => 𝓘(ℝ,E)
local instance quotientCharts : ChartedSpace E (TubeQuotient P.tube) := tubeChartedSpace P.tube
local instance quotientManifold : IsManifold IE ∞ (TubeQuotient P.tube) := tube_isManifold P.tube

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G] [T2Space M] in
include hPres in
/-- Original native form preservation gives the unchanged bilinear
point/orbit identity, not an additional assumption. -/
theorem originalPointPreservation (g : G) (u v : E) :
    originalFormBilinear eta.form (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = originalFormBilinear eta.form p u v :=
  (originalFormBilinear_apply eta.form (ψ.action g p) _ _).trans
    ((hPres g p u v).trans (originalFormBilinear_apply eta.form p u v).symm)

include hPres in
/-- SAME constructed model on the genuinely balanced actual radial tube. -/
def orbitModelForm : SymplecticForm E (TubeQuotient P.tube) :=
  canonicalAssociatedSymplecticForm S (originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p) C P.tube P.uniform.factorization
    (originalFormBilinear eta.form) rfl (originalFormBilinear_isAlt eta.form p)
    (originalPointPreservation eta hPres) P.uniform

/-- The actual original native symplectic pullback, not a supplied
second symplectic model or a form whose radical is assumed. -/
def orbitOriginalForm : SymplecticForm E (TubeQuotient P.tube) := originalQuotientSymplecticForm P.tube eta

include hPres in
/-- True original G preservation of the canonical model, as a native
full form pullback. -/
theorem orbitModelForm_left_G (a : G) :
    Form.pullback (E := E) (F := E) (quotientAction P.tube a) (orbitModelForm eta hPres S C P).form =
      (orbitModelForm eta hPres S C P).form :=
  canonicalAssociatedSymplecticForm_left_G (originalFormBilinear eta.form) S
    (originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p) C P.tube P.uniform.factorization
    (originalFormBilinear_isAlt eta.form p) (originalPointPreservation eta hPres) P.uniform a

include hPres in
/-- Canonical model is invariant under the actual full original action. -/
theorem orbitModelForm_invariant : ActualActionInvariantTwo P (orbitModelForm eta hPres S C P).form := by
  intro a q u v
  have h := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![u,v])
    (congrFun (orbitModelForm_left_G eta hPres S C P a) q)
  change (orbitModelForm eta hPres S C P).form (quotientAction P.tube a q)
    ((mfderiv IE IE (quotientAction P.tube a) q : E →L[ℝ] E) ∘ ![u,v]) = _ at h
  have hv : ((mfderiv IE IE (quotientAction P.tube a) q : E →L[ℝ] E) ∘ ![u,v]) =
      ![nativeActionDifferential P.tube a q u,nativeActionDifferential P.tube a q v] := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg ((orbitModelForm eta hPres S C P).form (quotientAction P.tube a q)) hv.symm).trans h

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G] [T2Space M] in
include hPres in
/-- Actual original form invariance from the WHOLE original action
preservation, not only the original point/orbit identity. -/
theorem orbitOriginalForm_invariant : ActualActionInvariantTwo P (orbitOriginalForm eta S C P).form :=
  actualTubeOriginalForm_invariant P eta hPres

include hPres in
/-- WHOLE ambient equality on the actual zero orbit is DERIVED from the
frozen signed original comparison. -/
theorem orbitForms_whole_zero (q : TubeQuotient P.tube) (hq : q ∈ zeroOrbit P.tube) :
    (orbitModelForm eta hPres S C P).form q = (orbitOriginalForm eta S C P).form q :=
  canonicalAssociatedSymplecticForm_zero_native_pullback (originalFormBilinear eta.form) S
    (originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p) C P.tube P.uniform.factorization
    (originalFormBilinear_isAlt eta.form p) (originalPointPreservation eta hPres) P.uniform eta.form
    (fun g u v ↦ (originalFormBilinear_apply eta.form (ψ.action g p) u v).symm) q hq

include hPres in
/-- Literal closed difference, with Moser orientation d alpha=w1-w0. -/
def orbitDifference : Form E (TubeQuotient P.tube) 2 :=
  (orbitOriginalForm eta S C P).form - (orbitModelForm eta hPres S C P).form

include hPres in
theorem orbitDifference_smooth : Form.IsSmooth (orbitDifference eta hPres S C P) :=
  difference_smooth _ _ (orbitModelForm eta hPres S C P).isSymplectic.1 (orbitOriginalForm eta S C P).isSymplectic.1

include hPres in
theorem orbitDifference_exterior_zero (q : TubeQuotient P.tube) : (orbitDifference eta hPres S C P).exteriorDerivative q = 0 :=
  globally_closed_exterior _ (difference_closed _ _ (orbitModelForm eta hPres S C P).isSymplectic.1
    (orbitOriginalForm eta S C P).isSymplectic.1 (orbitModelForm eta hPres S C P).isSymplectic.2.1
    (orbitOriginalForm eta S C P).isSymplectic.2.1) q

include hPres in
theorem orbitDifference_invariant : ActualActionInvariantTwo P (orbitDifference eta hPres S C P) := by
  intro a q u v
  exact congrArg₂ (fun x y : ℝ ↦ x-y) (orbitOriginalForm_invariant eta hPres S C P a q u v)
    (orbitModelForm_invariant eta hPres S C P a q u v)

include hPres in
theorem orbitDifference_whole_zero (q : TubeQuotient P.tube) (hq : q ∈ zeroOrbit P.tube) :
    orbitDifference eta hPres S C P q = 0 := by
  change (orbitOriginalForm eta S C P).form q - (orbitModelForm eta hPres S C P).form q = 0
  rw [← orbitForms_whole_zero eta hPres S C P q hq,sub_self]

include hPres in
/-- Exact retraction pullback vanishes because the difference is zero
on the WHOLE ambient fiber of its actual zero-orbit endpoint. -/
theorem orbitDifference_zero_retraction :
    Form.pullback (E := E) (F := E) (radialMap P.tube 0) (orbitDifference eta hPres S C P) = 0 := by
  funext q
  have hr := contraction_one_mem P q
  change radialMap P.tube (1-(1 : ℝ)) q ∈ zeroOrbit P.tube at hr
  rw [sub_self] at hr
  change (orbitDifference eta hPres S C P (radialMap P.tube 0 q)).compContinuousLinearMap _ = 0
  rw [orbitDifference_whole_zero eta hPres S C P _ hr]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

include hPres in
/-- Actual flattened radial integral of this closed difference. It is
not identified with any unproved original-timing integral. -/
def orbitRelativePrimitive : Form E (TubeQuotient P.tube) 1 := flatOrbitIntegral P (orbitDifference eta hPres S C P)

include hPres in
theorem orbitRelativePrimitive_smoothOn : Form.IsSmoothOn (orbitRelativePrimitive eta hPres S C P) univ :=
  flatOrbitIntegral_smoothOn P _ (globally_smooth_locally _ (orbitDifference_smooth eta hPres S C P) univ)

include hPres in
/-- Native actual d alpha=ORIGINAL pullback minus model, no equation witness. -/
theorem orbitRelativePrimitive_exterior (q : TubeQuotient P.tube) :
    (orbitRelativePrimitive eta hPres S C P).exteriorDerivative q = orbitDifference eta hPres S C P q :=
  flatOrbitIntegral_exterior P _ (globally_smooth_locally _ (orbitDifference_smooth eta hPres S C P) univ)
    (orbitDifference_exterior_zero eta hPres S C P) (orbitDifference_zero_retraction eta hPres S C P) q

include hPres in
theorem orbitRelativePrimitive_whole_zero (q : TubeQuotient P.tube) (hq : q ∈ zeroOrbit P.tube) :
    orbitRelativePrimitive eta hPres S C P q = 0 := flatOrbitIntegral_zero_on_orbit P _ q hq

include hPres in
/-- Genuine full G invariance of the actually constructed relative
primitive; no invariant primitive or averaged cutoff is assumed. -/
theorem orbitRelativePrimitive_invariant (a : G) (q : TubeQuotient P.tube) :
    oneFormPullback (nativeActionDifferential P.tube a q)
      (orbitRelativePrimitive eta hPres S C P (quotientAction P.tube a q)) = orbitRelativePrimitive eta hPres S C P q :=
  flatOrbitIntegral_action_pullback P _ (orbitDifference_invariant eta hPres S C P) a q

end CannasHarness.Chapter28OrbitInvariantRelativePrimitive

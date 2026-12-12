import CannasHarness.Chapter28ActualOrbitFlowEquivariance
/-! The actual complete auxiliary flow is constructed from the genuine
compact extension. A single invariant OPEN initial domain controls the
ORIGINAL Moser equation for the whole buffered clock. Auxiliary global
cutoff invariance is not assumed; actual flow equivariance follows in
a separate theorem by native uniqueness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OrbitRelativeSymplecticComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16BanyagaPencil
open CannasHarness.Smooth.Ch07NativePencilOpen
open CannasHarness.Smooth.Ch07RelativeInverseContraction
open CannasHarness.Smooth.Ch07RelativeMoserFieldSmooth
open CannasHarness.Smooth.Ch07ActualCompactCutoff
open CannasHarness.Smooth.Ch07NativeFieldCutoffExtension
open CannasHarness.Smooth.Ch07ActualCompactMoserField
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28OrbitMoserInvariantPencil
open CannasHarness.Chapter28OrbitEquivariantMoserField
open CannasHarness.Chapter28RawInvariantOrbitMoserData
open CannasHarness.Chapter28ActualTubeCompactControls
open CannasHarness.Chapter28NativeMoserTransportCarrier
open CannasHarness.Smooth.Ch07NoncompactTimeIntegration
open CannasHarness.Chapter28OrbitCompactMoserExtension
open CannasHarness.Chapter28NativeBufferedODEUniqueness
open CannasHarness.Chapter28InvariantFlowInitialDomain
open CannasHarness.Chapter28RadialActionNativeDerivatives
open CannasHarness.Chapter28ControlledOrbitMoserFlow
open CannasHarness.Chapter28ActualOrbitFlowEquivariance
open CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
open CannasHarness.Chapter28BasicDescentRegularity
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => TubeQuotient P.tube
local instance actualQuotientCharts : ChartedSpace E Q := tubeChartedSpace P.tube
local instance actualQuotientManifold : IsManifold IE ∞ Q := tube_isManifold P.tube


local instance quotientSigmaCompact : SigmaCompactSpace Q := actualTube_sigmaCompact P.tube
local instance quotientHausdorff : T2Space Q := actualTube_t2 P.tube
local instance chartedProd : ChartedSpace (ℝ×E) (ℝ×Q) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ×Q)
  infer_instance
local instance productManifold : IsManifold 𝓘(ℝ,ℝ×E) ∞ (ℝ×Q) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ Q




/-- True original equation, primitive and native nondegeneracy on the
SAME common initial domain instantiate the checked7.4 transport. -/
theorem actual_orbit_pencil_transport
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A)
    (t : ℝ) (ht : t∈timeInterval) (q : Q) (hq : q∈F.V) :
    Form.pullback (E := E) (F := E) (F.phi.atTime t)
      (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) q =
        (orbitModelForm eta hPres S C P).form q := by
  have hStay (s : ℝ) (hs : s∈timeInterval) (x : Q) (hx : x∈F.V) : F.phi.atTime s x∈A.U := by
    have h := F.all_transformed_stays x hx s (show s∈bufferedClock from ⟨by linarith [hs.1],by linarith [hs.2]⟩) (1 : G)
    rw [quotientAction_one] at h
    exact F.extension.original_domain ▸ F.extension.carrier.image_in_neighborhood _ h
  have hNd (s : ℝ) (hs : s∈timeInterval) (x : Q) (hx : x∈F.V) :=
    F.original_nondegenerate x hx s (show s∈bufferedClock from ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  have hEq (s : ℝ) (hs : s∈timeInterval) (x : Q) (hx : x∈F.V) :=
    F.original_equation x hx s (show s∈bufferedOpenClock from ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  exact native_pencil_transport (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P)
    A.U F.V A.open_U F.open_V F.V_in_U (orbitRelativePrimitive eta hPres S C P)
    (fun x ↦ (A.primitive_smooth x).mono (by intro y hy; exact ⟨hy.1,mem_univ _⟩))
    (fun x _ ↦ A.primitive_exterior x) F.phi hStay hNd hEq t ht q hq

/-- Correct native endpoint orientation: actual endpoint pulls back
ORIGINAL Gamma to constructed canonical Omega on this SAME domain. -/
theorem actual_orbit_endpoint_pullback
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A)
    (q : Q) (hq : q∈F.V) :
    Form.pullback (E := E) (F := E) (F.phi.atTime 1) (orbitOriginalForm eta S C P).form q =
      (orbitModelForm eta hPres S C P).form q := by
  have hp : pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) (1 : ℝ)=
      (orbitOriginalForm eta S C P).form := by simp only [pencil,sub_self,zero_smul,one_smul,zero_add]
  exact (congrArg (fun w : Form E Q 2 ↦ Form.pullback (E := E) (F := E) (F.phi.atTime 1) w q) hp).symm.trans
    (actual_orbit_pencil_transport eta hPres S C P A F 1 ⟨zero_le_one,le_rfl⟩ q hq)

/-- Actual nonlinear original-manifold map, with the precise canonical
quotient model, not a selected linear identification or matching witness. -/
def actualOrbitComparisonMap
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A) (q : Q) : M :=
  originalTubeMap P.tube (F.phi.atTime 1 q)

/-- A TRUE native diffeomorphism with actual smooth inverse on the old
open original tube. Its symplectic equation is asserted ONLY on F.V. -/
def actualOrbitComparisonDiffeomorph
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A) :
    Diffeomorph IE IE Q (tubeOpen P.tube) ∞ :=
  (F.phi.atTime 1).trans (actualTubeDiffeomorph P.tube)

/-- The genuine diffeomorphism is literally the same original map. -/
theorem actualOrbitComparisonDiffeomorph_val
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A) (q : Q) :
    (actualOrbitComparisonDiffeomorph eta hPres S C P A F q).val=
      actualOrbitComparisonMap eta hPres S C P A F q := rfl

/-- The native full ORIGINAL eta pullback equation is derived by actual
chain rule, not confused with only an orbit-tangent pullback. -/
theorem actual_original_orbit_symplectic_comparison
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A)
    (q : Q) (hq : q∈F.V) :
    Form.pullback (E := E) (F := E) (actualOrbitComparisonMap eta hPres S C P A F) eta.form q =
      (orbitModelForm eta hPres S C P).form q := by
  have h := tensor_pullback_comp_at (E := E) (F := E) (V := E)
    (F.phi.atTime 1) (originalTubeMap P.tube) eta.form q
    ((F.phi.atTime 1).contMDiff_toFun.mdifferentiableAt (by simp))
    ((originalTubeMap_smooth P.tube).mdifferentiableAt (by simp))
  exact h.symm.trans (actual_orbit_endpoint_pullback eta hPres S C P A F q hq)

/-- The nonlinear ORIGINAL-manifold comparison is genuinely G-equivariant
on the invariant initial domain, by derived actual flow uniqueness. -/
theorem actual_original_orbit_comparison_equivariant
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A)
    (a : G) (q : Q) (hq : q∈F.V) :
    actualOrbitComparisonMap eta hPres S C P A F (quotientAction P.tube a q)=
      ψ.action a (actualOrbitComparisonMap eta hPres S C P A F q) :=
  (congrArg (originalTubeMap P.tube) (actual_orbit_flow_equivariant_closed_unit eta hPres S C P A F a q hq 1
    ⟨zero_le_one,le_rfl⟩)).trans (quotientAction_identification P.tube a (F.phi.atTime 1 q))

/-- The zero orbit is fixed POINTWISE in the ORIGINAL manifold by the
comparison, not merely setwise or to first order. -/
theorem actual_original_orbit_comparison_zero
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A)
    (q : Q) (hq : q∈zeroOrbit P.tube) :
    actualOrbitComparisonMap eta hPres S C P A F q=originalTubeMap P.tube q :=
  congrArg (originalTubeMap P.tube) (F.fixed_zero_orbit q hq 1)

/-- The corrected comparison sends the actual same zero representative
to psi(g)p, not a differently normalized point or tangent frame. -/
theorem actual_original_orbit_comparison_zero_representative
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A) (g : G) :
    actualOrbitComparisonMap eta hPres S C P A F (tubeProjection P.tube (g,⟨0,P.tube.normal_zero⟩))=ψ.action g p := by
  rw [actual_original_orbit_comparison_zero eta hPres S C P A F _ ⟨g,rfl⟩,originalTubeMap_projection]
  change ψ.action g (C.chart.symm 0)=ψ.action g p
  rw [C.inverse_center]

/-- A true open neighborhood in ORIGINAL M is the corrected image of
the SAME invariant model initial domain. -/
theorem actual_original_orbit_comparison_open_image
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A) :
    IsOpen (actualOrbitComparisonMap eta hPres S C P A F '' F.V) := by
  let e := actualOrbitComparisonDiffeomorph eta hPres S C P A F
  have h := (tubeOpen P.tube).isOpen.isOpenMap_subtype_val _ (e.toHomeomorph.isOpenMap _ F.open_V)
  rw [←image_comp] at h
  change IsOpen (actualOrbitComparisonMap eta hPres S C P A F '' F.V) at h
  exact h

/-- The ORIGINAL image is G-invariant, despite using an arbitrary
auxiliary cutoff, by proved equivariance on the invariant source. -/
theorem actual_original_orbit_comparison_image_invariant
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A)
    (a : G) (x : M) (hx : x∈actualOrbitComparisonMap eta hPres S C P A F '' F.V) :
    ψ.action a x∈actualOrbitComparisonMap eta hPres S C P A F '' F.V := by
  obtain ⟨q,hq,rfl⟩ := hx
  exact ⟨quotientAction P.tube a q,(F.invariant_V a q).mpr hq,
    actual_original_orbit_comparison_equivariant eta hPres S C P A F a q hq⟩

/-- The true ORIGINAL image contains the ENTIRE original G orbit. -/
theorem actual_original_orbit_comparison_contains_original_orbit
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A) :
    range (fun g : G ↦ ψ.action g p)⊆actualOrbitComparisonMap eta hPres S C P A F '' F.V := by
  rintro _ ⟨g,rfl⟩
  exact ⟨tubeProjection P.tube (g,⟨0,P.tube.normal_zero⟩),F.zero_in_V ⟨g,rfl⟩,
    actual_original_orbit_comparison_zero_representative eta hPres S C P A F g⟩

end CannasHarness.Chapter28OrbitRelativeSymplecticComparison

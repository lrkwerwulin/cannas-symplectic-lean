import CannasHarness.Chapter28RawActualClosedCoupling
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28NativeParameterLiouville
open CannasHarness.Chapter28NativeParameterExterior
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualCouplingTwoFormSymmetry
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28RawActualClosedCoupling

section GenuineNativeParameter
variable {D E G S : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (B : E →L[ℝ] E →L[ℝ] ℝ) (R : S →L[ℝ] E)
local instance (priority := 100) parameterCharts : ChartedSpace (D×S) (G×S) :=
  nativeProductChartedSpace (D := D) (G := G) (S := S)
--1. Actual all-chart smooth Liouville one-form; native group, no supplied primitive.
example : Form.IsSmooth (nativeParameterLiouville (D := D) (G := G) B R) := by
  have h := nativeParameterLiouville_smooth (D := D) (E := E) (G := G) (S := S) B R
  exact h
--2. True native exterior identity, not a derivative matching assumption.
example : Form.exteriorDerivative (nativeParameterLiouville (D := D) (G := G) B R) =
    nativeParameterAlternatingForm B R := by
  have h := nativeParameterLiouville_exterior (D := D) (E := E) (G := G) (S := S) B R
  exact h
omit [Group G] [LieGroup 𝓘(ℝ,D) ∞ G] in
--3. Literal antisymmetrization with sign and factor; no alternating input hidden.
example (z : G×S) (vs : Fin 2 → D×S) :
    nativeParameterAlternatingForm B R z vs = (1/2 : ℝ)*
      (B (R (vs 0).2) (R (vs 1).2) - B (R (vs 1).2) (R (vs 0).2)) :=
  nativeParameterAlternatingForm_apply B R z vs
end GenuineNativeParameter

section ActualSource
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  (ψ : SmoothAction D G E M) (p : M) (W : Submodule ℝ E)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "X" => D×Fiber
local instance (priority := 100) actualSourceCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
omit [FiniteDimensional ℝ D] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
--4. Actual W inclusion and original tensor are used to construct kappa.
example (B : LinearMap.BilinForm ℝ E) :
    Form.IsSmooth (actualProductSliceLiouville (ψ := ψ) (p := p) W B) :=
  actualProductSliceLiouville_smooth (ψ := ψ) (p := p) W B
omit [FiniteDimensional ℝ D] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
--5. Actual d kappa on the whole original product, not only a slice restriction.
example (B : LinearMap.BilinForm ℝ E) :
    Form.exteriorDerivative (actualProductSliceLiouville (ψ := ψ) (p := p) W B) =
      actualProductSliceTwoForm (ψ := ψ) (p := p) W B :=
  actualProductSliceLiouville_exterior (ψ := ψ) (p := p) W B
--6. Full constructed primitive smoothness with no supplied form or derivative witness.
example (F : ActualOrbitLocalFactorization ψ p) (B : LinearMap.BilinForm ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W) :
    Form.IsSmooth (actualProductCouplingPrimitive W F B) :=
  actualProductCouplingPrimitive_smooth W F B hW
--7. Actual source two-form is smooth AND closed, with no closedness premise.
example (F : ActualOrbitLocalFactorization ψ p) (B : LinearMap.BilinForm ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W) :
    Form.IsSmooth (actualProductCouplingTwoForm W F B) ∧
      Form.IsClosed (actualProductCouplingTwoForm W F B) :=
  actualProductCouplingTwoForm_smooth_closed W F B hW
--8. Literal signed coupling formula everywhere on actual G×(annK×W).
example (F : ActualOrbitLocalFactorization ψ p) (B : LinearMap.BilinForm ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W) :
    actualProductCouplingTwoForm W F B = actualProductSliceTwoForm (ψ := ψ) (p := p) W B -
      Form.exteriorDerivative (actualProductCouplingPotential F W B) :=
  actualProductCouplingTwoForm_formula W F B hW
omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
--9. No factor/sign error: actual original alternating tensor on W tangent slots.
example (B : LinearMap.BilinForm ℝ E) (ha : B.IsAlt) (z : G×Fiber) (u v : X) :
    actualProductSliceTwoForm (ψ := ψ) (p := p) W B z ![u,v] = B u.2.2.val v.2.2.val :=
  actualProductSliceTwoForm_apply W B ha z u v
--10. Literal independence of every genuine readout/kernel-patch choice, not a new abstract model.
example (F F' : ActualOrbitLocalFactorization ψ p) (B : LinearMap.BilinForm ℝ E) :
    actualProductCouplingTwoForm W F B = actualProductCouplingTwoForm W F' B :=
  actualProductCouplingTwoForm_independent W F F' B
--11. Native balanced pullback invariance for all of the actual H; no connectedness supplied.
example [IsMulCommutative G] (F : ActualOrbitLocalFactorization ψ p)
    (omega : M → LinearMap.BilinForm ℝ E)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
    (h : ↥(ψ.stabilizer p)) :
    Form.pullback (actualBalancedSourceMap W hW h) (actualProductCouplingTwoForm W F (omega p)) =
      actualProductCouplingTwoForm W F (omega p) :=
  actualProductCouplingTwoForm_full_H W hW F omega homega h
end ActualSource

section RawHamiltonian
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
--12. Raw original data only: W, invariance, P, alpha, kappa, Omega and closedness are ALL constructed.
example (ψ : SmoothAction D G E M) (p : M)
    (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), omega p (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p v) :
    ∃ (F : ActualOrbitLocalFactorization ψ p) (S : ActualCanonicalOrbitFiber ψ p (omega p)),
      letI := nativeProductChartedSpace (D := D) (G := G)
        (S := (nativeKernelAnnihilator (ψ := ψ) (p := p)) × S.W)
      Form.IsSmooth (actualProductCouplingTwoForm S.W F (omega p)) ∧
      Form.IsClosed (actualProductCouplingTwoForm S.W F (omega p)) ∧
      (∀ h : ↥(ψ.stabilizer p),
        Form.pullback (actualBalancedSourceMap S.W S.slice_invariant h)
          (actualProductCouplingTwoForm S.W F (omega p)) = actualProductCouplingTwoForm S.W F (omega p)) ∧
      actualProductCouplingTwoForm S.W F (omega p) = actualProductSliceTwoForm S.W (omega p) -
        Form.exteriorDerivative (actualProductCouplingPotential F S.W (omega p)) ∧
      (∀ F' : ActualOrbitLocalFactorization ψ p,
        actualProductCouplingTwoForm S.W F (omega p) = actualProductCouplingTwoForm S.W F' (omega p)) :=
  exists_raw_actual_closed_coupling_source ψ p omega ha hn homega Hμ hdμ hinv hHam
end RawHamiltonian

#print axioms CannasHarness.Chapter28ActualCouplingTwoFormSymmetry.actualBalancedSourceMap_smooth
#print axioms CannasHarness.Chapter28ActualCouplingTwoFormSymmetry.actualProductSliceLiouville_full_H
#print axioms CannasHarness.Chapter28ActualCouplingTwoFormSymmetry.actualProductCouplingPrimitive_full_H
#print axioms CannasHarness.Chapter28ActualCouplingTwoFormSymmetry.actualProductCouplingTwoForm_full_H
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.nativeForm_inChart_sub
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.nativeForm_sub_smooth
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.native_exteriorDerivative_sub
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.actualProductSliceLiouville_exterior
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.actualProductSliceLiouville_smooth
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.actualProductCouplingPrimitive_smooth
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.actualProductCouplingTwoForm_smooth_closed
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.actualProductCouplingTwoForm_formula
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.actualProductSliceTwoForm_apply
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.actualProductCouplingTwoForm_independent
#print axioms CannasHarness.Chapter28NativeParameterExterior.nativeParameterAlternatingForm_apply
#print axioms CannasHarness.Chapter28NativeParameterExterior.nativeProductChart_parameter_jet
#print axioms CannasHarness.Chapter28NativeParameterExterior.nativeParameterLiouville_exterior_chart
#print axioms CannasHarness.Chapter28NativeParameterExterior.nativeParameterLiouville_exterior
#print axioms CannasHarness.Chapter28NativeParameterLiouville.nativeParameterLiouville_apply
#print axioms CannasHarness.Chapter28NativeParameterLiouville.nativeParameterLiouville_chart
#print axioms CannasHarness.Chapter28NativeParameterLiouville.nativeParameterLiouville_smooth
#print axioms CannasHarness.Chapter28RawActualClosedCoupling.exists_raw_actual_closed_coupling_source
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.actualProductSliceProjection
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.actualProductSliceLiouville
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.actualProductSliceTwoForm
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.actualProductCouplingPrimitive
#print axioms CannasHarness.Chapter28ActualProductCouplingTwoForm.actualProductCouplingTwoForm
#print axioms CannasHarness.Chapter28NativeParameterExterior.nativeParameterAlternatingForm
#print axioms CannasHarness.Chapter28NativeParameterLiouville.parameterLiouvilleCoefficient
#print axioms CannasHarness.Chapter28NativeParameterLiouville.nativeParameterLiouville

import CannasHarness.Chapter28NativeParameterExterior
import CannasHarness.Chapter28RawActualCouplingPotential

/-! ACTUALLY CONSTRUCTED signed source 2-form Omega=d(kappa-alpha)
on original G × (ann K × W), with exact Omega=omega_W-dalpha and
native C∞/closedness. This is not yet a basic/nondegenerate descended
associated model or an original orbit-neighborhood equivalence. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28NativeParameterLiouville
open CannasHarness.Chapter28NativeParameterExterior
open CannasHarness.Chapter28ActualProductCouplingPotential

section NativeAlgebra
variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Q] [ChartedSpace V Q] {k : ℕ}
/-- Actual native chart coefficients of a tensor difference. -/
theorem nativeForm_inChart_sub (A B : Form V Q k) (q : Q) :
    Form.inChart (A-B) q = Form.inChart A q - Form.inChart B q := by
  ext x vs
  rfl
/-- Actual native smoothness is preserved by subtraction. -/
theorem nativeForm_sub_smooth (A B : Form V Q k) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (A-B).IsSmooth := by
  intro q
  rw [nativeForm_inChart_sub]
  exact (hA q).sub (hB q)
/-- Native exterior linearity is proved from actual within derivatives
on open chart targets, not assumed for an abstract differential. -/
theorem native_exteriorDerivative_sub (A B : Form V Q k) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    Form.exteriorDerivative (A-B) = Form.exteriorDerivative A - Form.exteriorDerivative B := by
  funext q
  let c := chartAt V q
  let y := c q
  have hy : y ∈ c.target := c.map_source (mem_chart_source V q)
  have ha := (hA q y hy).differentiableWithinAt (by simp)
  have hb := (hB q y hy).differentiableWithinAt (by simp)
  have hD : extDerivWithin (Form.inChart (A-B) q) c.target y =
      extDerivWithin (Form.inChart A q) c.target y - extDerivWithin (Form.inChart B q) c.target y := by
    rw [nativeForm_inChart_sub]
    unfold extDerivWithin
    rw [fderivWithin_sub (c.open_target.uniqueDiffOn y hy) ha hb]
    exact map_sub (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ) _ _
  let dc : V →L[ℝ] V := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) c q
  have hNative : (extDerivWithin (Form.inChart (A-B) q) c.target y).compContinuousLinearMap dc =
      (extDerivWithin (Form.inChart A q) c.target y).compContinuousLinearMap dc -
        (extDerivWithin (Form.inChart B q) c.target y).compContinuousLinearMap dc := by
    rw [hD]
    ext vs
    rfl
  exact hNative

end NativeAlgebra

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} (W : Submodule ℝ E)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local instance (priority := 100) productCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local instance productManifold : IsManifold IX ∞ (G×Fiber) := by
  have h : IsManifold ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) ∞ (G×Fiber) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod

/-- Actual parameter-to-original-slice inclusion. -/
@[implicit_reducible]
def actualProductSliceProjection : Fiber →L[ℝ] E :=
  W.subtypeL.comp (ContinuousLinearMap.snd ℝ AnnK W)
/-- The actual native slice Liouville potential, not a supplied primitive. -/
@[implicit_reducible]
def actualProductSliceLiouville (B : LinearMap.BilinForm ℝ E) : Form X (G×Fiber) 1 :=
  nativeParameterLiouville (D := D) (E := E) (G := G) (S := Fiber) (nativeBilinContinuous B) (actualProductSliceProjection (ψ := ψ) (p := p) W)
/-- Actual alternating slice 2-form on the literal product. -/
@[implicit_reducible]
def actualProductSliceTwoForm (B : LinearMap.BilinForm ℝ E) : Form X (G×Fiber) 2 :=
  nativeParameterAlternatingForm (D := D) (E := E) (G := G) (S := Fiber) (nativeBilinContinuous B) (actualProductSliceProjection (ψ := ψ) (p := p) W)
/-- The signed coupling primitive kappa-alpha. -/
@[implicit_reducible]
def actualProductCouplingPrimitive (F : ActualOrbitLocalFactorization ψ p)
    (B : LinearMap.BilinForm ℝ E) : Form X (G×Fiber) 1 :=
  actualProductSliceLiouville (ψ := ψ) (p := p) W B - actualProductCouplingPotential F W B
/-- ACTUALLY CONSTRUCTED signed minimal-coupling source 2-form. -/
@[implicit_reducible]
def actualProductCouplingTwoForm (F : ActualOrbitLocalFactorization ψ p)
    (B : LinearMap.BilinForm ℝ E) : Form X (G×Fiber) 2 :=
  Form.exteriorDerivative (actualProductCouplingPrimitive W F B)

omit [FiniteDimensional ℝ D] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Literal d kappa=the actual slice two-form. -/
theorem actualProductSliceLiouville_exterior (B : LinearMap.BilinForm ℝ E) :
    Form.exteriorDerivative (actualProductSliceLiouville (ψ := ψ) (p := p) W B) =
      actualProductSliceTwoForm (ψ := ψ) (p := p) W B := by
  unfold actualProductSliceLiouville actualProductSliceTwoForm
  have hInst := nativeParameterLiouville_exterior (D := D) (E := E) (G := G) (S := Fiber)
    (nativeBilinContinuous B) (actualProductSliceProjection (ψ := ψ) (p := p) W)
  exact hInst

omit [FiniteDimensional ℝ D] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- The actual native slice Liouville form has proved all-chart C∞. -/
theorem actualProductSliceLiouville_smooth (B : LinearMap.BilinForm ℝ E) :
    Form.IsSmooth (actualProductSliceLiouville (ψ := ψ) (p := p) W B) := by
  unfold actualProductSliceLiouville
  have hInst := nativeParameterLiouville_smooth (D := D) (E := E) (G := G) (S := Fiber)
    (nativeBilinContinuous B) (actualProductSliceProjection (ψ := ψ) (p := p) W)
  exact hInst

/-- Native all-chart smoothness, with no primitive/form witness supplied. -/
theorem actualProductCouplingPrimitive_smooth (F : ActualOrbitLocalFactorization ψ p)
    (B : LinearMap.BilinForm ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W),
      CannasHarness.Chapter28ActualStabilizerHaarCoordinate.stabilizerRepresentation ψ p h w.val ∈ W) :
    Form.IsSmooth (actualProductCouplingPrimitive W F B) := by
  have hK := actualProductSliceLiouville_smooth (ψ := ψ) (p := p) W B
  have hA := actualProductCouplingPotential_smooth F W B hW
  have hSub := nativeForm_sub_smooth (V := X) (Q := G×Fiber)
    (actualProductSliceLiouville (ψ := ψ) (p := p) W B) (actualProductCouplingPotential F W B) hK hA
  exact hSub

/-- Genuine smooth/closed source 2-form by native exactness. No
basicness, nondegeneracy, quotient descent or normal form is inferred. -/
theorem actualProductCouplingTwoForm_smooth_closed (F : ActualOrbitLocalFactorization ψ p)
    (B : LinearMap.BilinForm ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W),
      CannasHarness.Chapter28ActualStabilizerHaarCoordinate.stabilizerRepresentation ψ p h w.val ∈ W) :
    Form.IsSmooth (actualProductCouplingTwoForm W F B) ∧
      Form.IsClosed (actualProductCouplingTwoForm W F B) := by
  exact ⟨exteriorDerivative_isSmooth (E := X) (M := G×Fiber) _ (actualProductCouplingPrimitive_smooth W F B hW),
    exteriorDerivative_isClosed (E := X) (M := G×Fiber) _ (actualProductCouplingPrimitive_smooth W F B hW)⟩

/-- The full native SIGNED coupling formula, not only restriction to a
section: Omega=omega_W-dalpha on the whole original product. -/
theorem actualProductCouplingTwoForm_formula (F : ActualOrbitLocalFactorization ψ p)
    (B : LinearMap.BilinForm ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W),
      CannasHarness.Chapter28ActualStabilizerHaarCoordinate.stabilizerRepresentation ψ p h w.val ∈ W) :
    actualProductCouplingTwoForm W F B = actualProductSliceTwoForm (ψ := ψ) (p := p) W B -
      Form.exteriorDerivative (actualProductCouplingPotential F W B) := by
  have hK := actualProductSliceLiouville_smooth (ψ := ψ) (p := p) W B
  have hD := native_exteriorDerivative_sub (V := X) (Q := G×Fiber) (actualProductSliceLiouville (ψ := ψ) (p := p) W B)
    (actualProductCouplingPotential F W B) hK (actualProductCouplingPotential_smooth F W B hW)
  have hKext := actualProductSliceLiouville_exterior (ψ := ψ) (p := p) W B
  exact hD.trans (congrArg (fun A : Form X (G×Fiber) 2 ↦ A -
    Form.exteriorDerivative (actualProductCouplingPotential F W B)) hKext)

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- For the original alternating tensor, the slice form is literally
omega_p on the actual W tangent slots, with no extra factor/sign. -/
theorem actualProductSliceTwoForm_apply (B : LinearMap.BilinForm ℝ E) (hB : B.IsAlt)
    (z : G×Fiber) (u v : X) :
    actualProductSliceTwoForm (ψ := ψ) (p := p) W B z ![u,v] = B u.2.2.val v.2.2.val := by
  rw [actualProductSliceTwoForm,nativeParameterAlternatingForm_apply]
  change (1/2 : ℝ)*(B u.2.2.val v.2.2.val - B v.2.2.val u.2.2.val) = _
  rw [← hB.neg_eq u.2.2.val v.2.2.val]
  ring

/-- Canonical independence from the genuine original kernel patch;
projection and slice are unchanged as in the preceding stage. -/
theorem actualProductCouplingTwoForm_independent (F F' : ActualOrbitLocalFactorization ψ p)
    (B : LinearMap.BilinForm ℝ E) :
    actualProductCouplingTwoForm W F B = actualProductCouplingTwoForm W F' B := by
  unfold actualProductCouplingTwoForm actualProductCouplingPrimitive
  rw [actualProductCouplingPotential_independent F W F' B]

end CannasHarness.Chapter28ActualProductCouplingTwoForm

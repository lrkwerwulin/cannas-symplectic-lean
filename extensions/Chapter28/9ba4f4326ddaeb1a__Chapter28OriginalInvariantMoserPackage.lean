import CannasHarness.Chapter28ActualBochnerSymplecticModel
import CannasHarness.Chapter28NativeInvariantMoserField

/-! RAW-original arbitrary-dimensional compact-group invariant Moser
PACKAGE. Actual chart, actual original pulled-back form, actual radial
integral, actual inverse-duality field and common invariant time-open
domain are all CONSTRUCTED. No flow or symplectic chart is claimed yet. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalInvariantMoserPackage
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28ActualBochnerSymplecticModel
open CannasHarness.Chapter28InvariantRadialPrimitive
open CannasHarness.Chapter28NativeInvariantMoserField
open NativeRelativeFormHomotopy
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Alt2" => E [⋀^Fin 2]→L[ℝ] ℝ

def modelCoefficient {ψ : SmoothAction D G E M} {η : SymplecticForm E M}
    {p : M} {hp : ∀ g : G, ψ.action g p = p} (C : LocalInvariantSymplecticModel ψ η p hp) : E → Alt2 :=
  Form.pullback C.chart.symm η.form

/-- All functions below are the literal integral and native inverse
formulas, not separate witness functions. Every field is an OUTPUT of
the raw-original theorem, not additional local hypotheses. -/
structure ActualInvariantMoserPackage (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (p : M) (hp : ∀ g : G, ψ.action g p = p) where
  model : LocalInvariantSymplecticModel ψ η p hp
  domain : Set E
  domain_open : IsOpen domain
  origin_mem : (0 : E) ∈ domain
  subset_chart : domain ⊆ model.chart.target
  convex : Convex ℝ domain
  radial : HomotopyStable (0 : End E) domain
  invariant : ∀ g : G, MapsTo (fixedTangentRepresentation ψ p hp g) domain domain
  primitive_smooth : ContDiffOn ℝ ∞ (invariantPrimitive (modelCoefficient model)) domain
  primitive_center : invariantPrimitive (modelCoefficient model) 0 = 0
  primitive_first_jet : HasFDerivAt (invariantPrimitive (modelCoefficient model)) (0 : E →L[ℝ] Dual E) 0
  primitive_exterior : ∀ x ∈ domain, ∀ a b : E,
    fderiv ℝ (invariantPrimitive (modelCoefficient model)) x a b -
      fderiv ℝ (invariantPrimitive (modelCoefficient model)) x b a =
        modelCoefficient model x ![a,b] - modelCoefficient model 0 ![a,b]
  primitive_invariant : ∀ g x, x ∈ domain → ∀ a : E,
    invariantPrimitive (modelCoefficient model) (fixedTangentRepresentation ψ p hp g x)
      (fixedTangentRepresentation ψ p hp g a) = invariantPrimitive (modelCoefficient model) x a
  regular : ∀ q ∈ Icc (-1 : ℝ) 2 ×ˢ domain, Function.Bijective (pencilFlat (modelCoefficient model) q)
  vector_smooth : ContDiffOn ℝ ∞ (nativeMoserVector (modelCoefficient model)) (Ioo (-1 : ℝ) 2 ×ˢ domain)
  vector_center : ∀ t : ℝ, nativeMoserVector (modelCoefficient model) (t,0) = 0
  vector_equation : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ domain,
    pencilFlat (modelCoefficient model) q (nativeMoserVector (modelCoefficient model) q) =
      -invariantPrimitive (modelCoefficient model) q.2
  vector_equivariant : ∀ g : G, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ domain,
    fixedTangentRepresentation ψ p hp g (nativeMoserVector (modelCoefficient model) (t,x)) =
      nativeMoserVector (modelCoefficient model) (t,fixedTangentRepresentation ψ p hp g x)

/-- RAW ORIGINAL: construct the actual invariant radial primitive and
actual C-infinity equivariant Moser field for the original symplectic
form at the original compact-group fixed point. Whole-time pencil
regularity and a true open time neighborhood are derived. Neither a
primitive, field, flow, equivariant chart, nondegenerate pencil nor a
local model is assumed. The remaining step is the TRUE local flow and
pullback variation; this theorem does not silently postulate it. -/
theorem exists_actual_original_invariant_moser_package
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (p : M) (hp : ∀ g : G, ψ.action g p = p) (hη : ψ.IsSymplectic η) :
    Nonempty (ActualInvariantMoserPackage ψ η p hp) := by
  obtain ⟨C⟩ := exists_actual_invariant_symplectic_model ψ η p hp hη
  let R := fixedTangentRepresentation ψ p hp
  let W : E → Alt2 := modelCoefficient C
  have hC0 : (0 : E) ∈ C.chart.target := by
    rw [← C.center]
    exact C.chart.map_source C.center_mem
  have hWC : ContDiffOn ℝ ∞ W C.chart.target := C.coefficient_smooth
  obtain ⟨V,hV,h0V,hVsub,hVreg⟩ := exists_uniform_regular_pencil C.chart.open_target hC0 W hWC
    (C.coefficient_nondegenerate 0 hC0)
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hV (0 : E) h0V
  let U := invariantRadialDomain R r
  have hUsub : U ⊆ V := (invariantRadialDomain_subset_ball R r).trans hBall
  have hSub : U ⊆ C.chart.target := hUsub.trans hVsub
  have hR : Continuous (fun g : G ↦ (R g).toContinuousLinearMap) :=
    (fixedTangentRepresentation_contMDiff ψ p hp).continuous
  have hJoint : Continuous (fun q : G × E ↦ R q.1 q.2) :=
    (hR.comp continuous_fst).clm_apply continuous_snd
  have hU : IsOpen U := invariantRadialDomain_isOpen R r hJoint
  have h0U : (0 : E) ∈ U := invariantRadialDomain_zero R hr
  have hConv : Convex ℝ U := invariantRadialDomain_convex R r
  have hS : HomotopyStable (0 : End E) U := invariantRadialDomain_homotopyStable R r
  have hMap (g : G) : MapsTo (R g) U U := fun x hx ↦ (invariantRadialDomain_invariant R r g x).mpr hx
  have hWU : ContDiffOn ℝ ∞ W U := hWC.mono hSub
  have hClosed : ∀ x ∈ U, extDeriv W x = 0 := fun x hx ↦ C.coefficient_closed x (hSub hx)
  have hInv (g : G) (x : E) (hx : x ∈ U) (a b : E) : W (R g x) ![R g a,R g b] = W x ![a,b] :=
    C.coefficient_invariant g x (hSub hx) a b
  have hα := invariantPrimitive_smooth_exact hU hS W hWU hClosed
  have hαInv (g : G) (x : E) (hx : x ∈ U) (a : E) :
      invariantPrimitive W (R g x) (R g a) = invariantPrimitive W x a :=
    invariantPrimitive_equivariant R hS h0U hMap W hWU hInv g x hx a
  have hReg (q : ℝ × E) (hq : q ∈ Icc (-1 : ℝ) 2 ×ˢ U) : Function.Bijective (pencilFlat W q) :=
    hVreg q.1 hq.1 q.2 (hUsub hq.2)
  have hTime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Icc (-1 : ℝ) 2 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨{
    model := C
    domain := U
    domain_open := hU
    origin_mem := h0U
    subset_chart := hSub
    convex := hConv
    radial := hS
    invariant := hMap
    primitive_smooth := hα.1
    primitive_center := invariantPrimitive_center W
    primitive_first_jet := invariantPrimitive_first_jet hU hS h0U W hWU
    primitive_exterior := hα.2
    primitive_invariant := hαInv
    regular := hReg
    vector_smooth := nativeMoserVector_smooth W hWU hα.1 (fun q hq ↦ hReg q ⟨⟨hq.1.1.le,hq.1.2.le⟩,hq.2⟩)
    vector_center := nativeMoserVector_origin W
    vector_equation := fun q hq ↦ nativeMoserVector_equation W q (hReg q ⟨hTime q.1 hq.1,hq.2⟩)
    vector_equivariant := ?_ }⟩
  intro g t ht x hx
  have hZero (a b : E) : W 0 ![R g a,R g b] = W 0 ![a,b] := by
    simpa only [map_zero] using hInv g 0 h0U a b
  exact nativeMoserVector_covariant R W g x t
    (hReg (t,x) ⟨hTime t ht,hx⟩) (hReg (t,R g x) ⟨hTime t ht,hMap g hx⟩)
    (pencilFlat_covariant R W g x t hZero (hInv g x hx)) (hαInv g x hx)

end CannasHarness.Chapter28OriginalInvariantMoserPackage

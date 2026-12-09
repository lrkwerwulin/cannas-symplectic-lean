import CannasHarness.CodexAIGCUnnumbered26HamiltonianExact
import CannasHarness.CodexAIGCUnnumbered17TopFormLinearity
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set Bundle

namespace CannasHarness.Smooth.Ch26HamiltonianExact

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private abbrev AltOne (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin 1]→L[ℝ] ℝ

private def chartContraction (w : SymplecticForm E M) (p : M) (y : E) :
    E →L[ℝ] AltOne E :=
  (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1))
    (Form.inChart w.form p y)

private theorem chartContraction_smooth (w : SymplecticForm E M) (p : M) :
    ContDiffOn ℝ ∞ (chartContraction w p) (chartAt E p).target := by
  let C := ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)
  have hC : ContDiff ℝ ∞ C :=
    LinearIsometry.contDiff (𝕜 := ℝ) (n := ∞)
    (E := E [⋀^Fin (1 + 1)]→L[ℝ] ℝ) (F := E →L[ℝ] AltOne E) (by exact C)
  exact hC.comp_contDiffOn (w.isSymplectic.1 p)

private theorem chartContraction_eval (w : SymplecticForm E M) (p : M) (y u : E) :
    chartContraction w p y u =
      ((contractionEquiv w ((chartAt E p).symm y))
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y u)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y) := by
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form ((chartAt E p).symm y)
  let S : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y
  change (W.compContinuousLinearMap S).curryLeft u = (W.curryLeft (S u)).compContinuousLinearMap S
  exact ContinuousAlternatingMap.curryLeft_compContinuousLinearMap _ _ _

private theorem chartContraction_injective (w : SymplecticForm E M) (p : M) {y : E}
    (hy : y ∈ (chartAt E p).target) : Function.Injective (chartContraction w p y) := by
  let e := chartAt E p
  let q := e.symm y
  have he : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) :=
    mdifferentiable_chart (I := 𝓘(ℝ,E)) p
  let S := he.symm.mfderiv hy
  change Function.Injective (chartContraction w p y)
  intro u v huv
  rw [chartContraction_eval, chartContraction_eval] at huv
  apply S.injective
  apply (contractionEquiv w q).injective
  ext a
  change (contractionEquiv w q) (S u) a = (contractionEquiv w q) (S v) a
  have hh := congrArg (fun b : AltOne E => b (fun i => S.symm (a i))) huv
  change (contractionEquiv w q) (S u) (fun i => S (S.symm (a i))) =
    (contractionEquiv w q) (S v) (fun i => S (S.symm (a i))) at hh
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hh

private theorem chartContraction_invertible (w : SymplecticForm E M) (p : M) {y : E}
    (hy : y ∈ (chartAt E p).target) : (chartContraction w p y).IsInvertible := by
  let C := contractionEquiv w ((chartAt E p).symm y)
  letI : FiniteDimensional ℝ (AltOne E) :=
    FiniteDimensional.of_injective C.symm.toLinearMap C.symm.injective
  let e := (chartContraction w p y).toLinearMap.linearEquivOfInjective
    (chartContraction_injective w p hy) C.finrank_eq
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

/-- The pointwise inverse contraction with the actual symplectic form is
a smooth tangent section for every smooth global one-form. -/
theorem inverseContraction_smooth (w : SymplecticForm E M) (A : Form E M 1)
    (hA : A.IsSmooth) :
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).tangent) ∞
      (fun q => (⟨q, (contractionEquiv w q).symm (A q)⟩ : TangentBundle 𝓘(ℝ,E) M)) := by
  let σ : M → TangentBundle 𝓘(ℝ,E) M := fun q => ⟨q, (contractionEquiv w q).symm (A q)⟩
  intro p
  let e := chartAt E p
  let τ := trivializationAt E (TangentSpace 𝓘(ℝ,E)) p
  have hp : p ∈ e.source := mem_chart_source E p
  have hmaps : MapsTo σ e.source τ.source := by
    intro q hq
    change σ q ∈ (trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).source
    rw [TangentBundle.trivializationAt_source]
    exact hq
  let he : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) :=
    mdifferentiable_chart (I := 𝓘(ℝ,E)) p
  have hinv : ContDiffOn ℝ ∞ (fun y => (chartContraction w p y).inverse) e.target := by
    intro y hy
    exact ((chartContraction_invertible w p hy).contDiffAt_map_inverse).comp_contDiffWithinAt y
      ((chartContraction_smooth w p) y hy)
  have hcoord : ContDiffOn ℝ ∞
      (fun y => (chartContraction w p y).inverse (Form.inChart A p y)) e.target :=
    hinv.clm_apply (hA p)
  have hcoords : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
      (fun q => (τ (σ q)).2) e.source := by
    have hc := (contMDiffOn_iff_contDiffOn.mpr hcoord).comp
      (contMDiffOn_chart (H := E) (x := p)) e.mapsTo
    refine hc.congr ?_
    intro q hq
    let D := he.mfderiv hq
    have htarget : e q ∈ e.target := e.map_source hq
    have hleft : e.symm (e q) = q := e.left_inv hq
    rw [tangentTrivialization_snd_eq_chartDerivative p q hq]
    change D ((contractionEquiv w q).symm (A q)) =
      (chartContraction w p (e q)).inverse (Form.inChart A p (e q))
    symm
    apply ((chartContraction_invertible w p htarget).inverse_apply_eq).2
    rw [chartContraction_eval]
    have hs : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e q))
        (D ((contractionEquiv w q).symm (A q))) = (contractionEquiv w q).symm (A q) := by
      exact congrArg (fun f : E →L[ℝ] E => f ((contractionEquiv w q).symm (A q)))
        (he.symm_comp_deriv hq)
    rw [hs]
    symm
    change ((contractionEquiv w (e.symm (e q))) ((contractionEquiv w q).symm (A q))).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e q)) =
      (A (e.symm (e q))).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e q))
    rw [hleft, LinearEquiv.apply_symm_apply]
    rfl
  exact (((Bundle.Trivialization.contMDiffOn_iff (e := τ) hmaps).mpr
    ⟨contMDiff_id.contMDiffOn,hcoords⟩).contMDiffAt (e.open_source.mem_nhds hp))

/-- The global native field solving the contraction equation. -/
def inverseContractionField (w : SymplecticForm E M) (A : Form E M 1)
    (hA : A.IsSmooth) : SmoothVectorField E M where
  atPoint q := (contractionEquiv w q).symm (A q)
  smooth := inverseContraction_smooth w A hA

theorem inverseContractionField_contract (w : SymplecticForm E M)
    (A : Form E M 1) (hA : A.IsSmooth) :
    Form.contract w.form (inverseContractionField w A hA).atPoint = A := by
  funext p
  change (contractionEquiv w p) ((contractionEquiv w p).symm (A p)) = A p
  exact (contractionEquiv w p).apply_symm_apply _

/-- A genuine smooth Hamiltonian has a genuine smooth Hamiltonian field,
not merely a pointwise solution of the contraction equation. -/
theorem hamiltonianVector_hasSmoothRepresentative (w : SymplecticForm E M)
    (H : SmoothHamiltonians E M) :
    ∃ X : SmoothVectorField E M, X.atPoint = hamiltonianVector w H.1 ∧
      IsHamiltonianVectorField w H.1 X := by
  have hA : (scalarDifferentialForm (E := E) H.1).IsSmooth := by
    rw [← exteriorDerivative_functionZeroForm H.1 H.2]
    exact Ch17HodgeOverlap.realExteriorDerivative_isSmooth _
      ((functionZeroForm_isSmooth_iff H.1).mpr H.2)
  let X := inverseContractionField w (scalarDifferentialForm H.1) hA
  refine ⟨X,rfl,(hamiltonianVectorField_iff_contraction_scalarDifferential w H.1 X).mpr ?_⟩
  exact ⟨H.2,inverseContractionField_contract w _ hA⟩

open Ch17TopFormLinearity in
omit [FiniteDimensional ℝ E] in
/-- All elements of the actual global de Rham cocycle submodule in degree
one are smooth and closed; taking the span introduces no new fields. -/
theorem globalOneCocycle_isSmooth_closed
    (A : deRhamCocycles E M univ 1) : A.1.IsSmooth ∧ A.1.IsClosed := by
  let D : SmoothForms (E := E) (M := M) 1 →ₗ[ℝ] SmoothForms (E := E) (M := M) 2 :=
    smoothExteriorDerivative rfl
  let K : Submodule ℝ (Form E M 1) := D.ker.map (smoothFormSubmodule 1).subtype
  have hsub : deRhamCocycles E M univ 1 ≤ K := by
    apply Submodule.span_le.mpr
    intro a ha
    have hs : a.IsSmooth := by
      intro p
      simpa using ha.1 p
    refine ⟨⟨a,hs⟩, ?_, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change a.exteriorDerivative = 0
    funext p
    exact ha.2 p (mem_univ p)
  rcases hsub A.2 with ⟨a, hker, ha⟩
  have hext : a.1.exteriorDerivative = 0 :=
    congrArg (fun u : SmoothForms (E := E) (M := M) 2 => u.1) (LinearMap.mem_ker.mp hker)
  have hclosed : a.1.IsClosed := by
    intro p y hy
    rw [← Ch17HodgeOverlap.realExteriorDerivative_inChart a.1 a.2 p hy, hext]
    rfl
  change a.1 = A.1 at ha
  rw [← ha]
  exact ⟨a.2,hclosed⟩

/-- The literal contraction-class map is onto the existing global degree-one
de Rham quotient, without compactness, orientation, or connectedness. -/
theorem symplecticClass_surjective (w : SymplecticForm E M) :
    Function.Surjective (symplecticClass w) := by
  intro c
  refine Quotient.inductionOn' c ?_
  intro A
  obtain ⟨hA,hC⟩ := globalOneCocycle_isSmooth_closed A
  let X := inverseContractionField w A.1 hA
  have heq : Form.contract w.form X.atPoint = A.1 := inverseContractionField_contract w A.1 hA
  have hx : IsSymplecticVectorField w X := by
    unfold IsSymplecticVectorField
    rw [heq]
    exact hC
  refine ⟨⟨X,hx⟩,?_⟩
  change deRhamClass _ = deRhamClass A
  apply congrArg deRhamClass
  exact Subtype.ext heq

#print axioms inverseContraction_smooth
#print axioms inverseContractionField_contract
#print axioms hamiltonianVector_hasSmoothRepresentative
#print axioms globalOneCocycle_isSmooth_closed
#print axioms symplecticClass_surjective
end CannasHarness.Smooth.Ch26HamiltonianExact

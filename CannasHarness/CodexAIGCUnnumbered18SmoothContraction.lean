import CannasHarness.CodexAIGCUnnumbered18ScalarNormalization
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! §18.1, printed p.106, p000114:b009. Smoothness of the contraction
comes from the actual tangent-bundle trivialization; it is not an
extra hypothesis in the global de Rham obstruction. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff Manifold
open Set Bundle
namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The actual tangent fiber coordinate is the derivative of the chart. -/
theorem tangentTrivialization_snd_eq_chartDerivative (p q : M)
    (hq : q ∈ (chartAt E p).source) (v : TangentSpace 𝓘(ℝ, E) q) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
      (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) M)).2 =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) q v := by
  have hd := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).mdifferentiableAt hq
  unfold mfderiv
  rw [if_pos hd, TangentBundle.trivializationAt_apply]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, extChartAt_coe, modelWithCornersSelf_coe] <;> rfl

/-- The coordinate coefficients of a smooth vector field are smooth. -/
theorem smoothVectorField_coordInChart (X : SmoothVectorField E M) (p : M) :
    ContDiffOn ℝ ∞ (fun y : E =>
      let q := (chartAt E p).symm y
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) q (X.atPoint q)) (chartAt E p).target := by
  let e := chartAt E p
  let τ := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  let σ : M → TangentBundle 𝓘(ℝ, E) M := fun q => ⟨q, X.atPoint q⟩
  have hmaps : MapsTo σ e.source τ.source := by
    intro q hq
    change σ q ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).source
    rw [TangentBundle.trivializationAt_source]
    exact hq
  have hσ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞ σ e.source :=
    X.smooth.contMDiffOn
  have hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun q => (τ (σ q)).2) e.source :=
    ((Bundle.Trivialization.contMDiffOn_iff (e := τ) hmaps).mp hσ).2
  have he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hc := contMDiffOn_iff_contDiffOn.mp (hf.comp he e.symm.mapsTo)
  refine hc.congr ?_
  intro y hy
  exact (tangentTrivialization_snd_eq_chartDerivative p (e.symm y) (e.map_target hy)
    (X.atPoint (e.symm y))).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual contraction is smooth in the harness atlas. -/
theorem smooth_actualSymplecticContraction (w : SymplecticForm E M) (X : SmoothVectorField E M) :
    Form.IsSmooth (Form.contract w.form X.atPoint) := by
  intro p
  let e := chartAt E p
  let C := ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)
  have hC0 := LinearIsometry.contDiff (𝕜 := ℝ) (n := ∞)
    (E := E [⋀^Fin (1 + 1)]→L[ℝ] ℝ) (F := E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) (by exact C)
  have hC : ContDiffOn ℝ ∞ (C ∘ Form.inChart w.form p) e.target :=
    hC0.comp_contDiffOn (w.isSymplectic.1 p)
  have h := hC.clm_apply (smoothVectorField_coordInChart X p)
  refine h.congr ?_
  intro y hy
  let q := e.symm y
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q
  let S : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y
  have hq : q ∈ e.source := e.map_target hy
  have he : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    mdifferentiable_chart (I := 𝓘(ℝ, E)) p
  have hInv : S.comp D = ContinuousLinearMap.id ℝ E := by
    have h0 := he.symm_comp_deriv hq
    let Sf : E → E →L[ℝ] E := fun z => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z
    have h1 : Sf (e q) = S := congrArg Sf (e.right_inv hy)
    exact (congrArg (fun L : E →L[ℝ] E => L.comp D) h1).symm.trans h0
  have hv : S (D (X.atPoint q)) = X.atPoint q :=
    congrArg (fun L : E →L[ℝ] E => L (X.atPoint q)) hInv
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form q
  let x : E := X.atPoint q
  change (W.curryLeft x).compContinuousLinearMap S =
    (W.compContinuousLinearMap S).curryLeft (D x)
  have hv' : S (D x) = x := hv
  rw [ContinuousAlternatingMap.curryLeft_compContinuousLinearMap, hv']

/-- Global de Rham obstruction, without a separate smooth-contraction assumption. -/
theorem contractionDeRhamObstruction_eq_zero_iff_hamiltonian (w : SymplecticForm E M)
    (X : SmoothVectorField E M) (hx : IsSymplecticVectorField w X) :
    contractionDeRhamClass w X (smooth_actualSymplecticContraction w X) hx = 0 ↔
      ∃ H, IsHamiltonianVectorField w H X :=
  contractionDeRhamClass_eq_zero_iff_hamiltonian w X (smooth_actualSymplecticContraction w X) hx

theorem hamiltonian_exists_of_globalDeRhamOne_zero
    [Subsingleton (DeRhamCohomology E M univ 1)]
    (w : SymplecticForm E M) (X : SmoothVectorField E M) (hx : IsSymplecticVectorField w X) :
    ∃ H, IsHamiltonianVectorField w H X :=
  (contractionDeRhamObstruction_eq_zero_iff_hamiltonian w X hx).mp (Subsingleton.elim _ _)

#print axioms tangentTrivialization_snd_eq_chartDerivative
#print axioms smoothVectorField_coordInChart
#print axioms smooth_actualSymplecticContraction
#print axioms contractionDeRhamObstruction_eq_zero_iff_hamiltonian
#print axioms hamiltonian_exists_of_globalDeRhamOne_zero

end CannasHarness.Smooth

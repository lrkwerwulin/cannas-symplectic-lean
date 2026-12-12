import CannasHarness.CodexAIGCHamiltonian
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! NEW narrow checked chart/covector inversion support for Theorem18.9.
The old inverse-contraction proof had unrelated global Hodge imports.
Only the necessary actual local declarations are rederived here, with a
new actual smooth scalar differential proof. No original credit for this
scoped support reconstruction and no old source modification. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold
open Set Filter Topology Bundle
namespace CannasHarness.Smooth.Ch18SmoothHamiltonianSection
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] in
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
    Function.id_comp, extChartAt_coe, modelWithCornersSelf_coe]; rfl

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
  exact (((Bundle.Trivialization.contMDiffOn_iff (e := τ) hmaps).mpr
    ⟨contMDiff_id.contMDiffOn,hcoords⟩).contMDiffAt (e.open_source.mem_nhds hp))

/-- The actual global scalar differential, not a supplied smooth one-form. -/
def scalarForm (H : M → ℝ) : Form E M 1 := fun p =>
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p)

omit [FiniteDimensional ℝ E] in
/-- Actual native smoothness of dH from the original smooth scalar H,
proved in each true inverse chart, without importing global Hodge theory. -/
theorem scalarForm_smooth (H : M → ℝ) (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H) :
    (scalarForm (E := E) H).IsSmooth := by
  intro p
  let e := chartAt E p
  let f : E → ℝ := H ∘ e.symm
  have hf : ContDiffOn ℝ ∞ f e.target :=
    ((hH.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ,E))))).contDiffOn
  let O : (E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hO : ContDiff ℝ ∞ O :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] ℝ) (F := E [⋀^Fin 1]→L[ℝ] ℝ) O
  have hs : ContDiffOn ℝ ∞ (fun y => O (fderiv ℝ f y)) e.target :=
    hO.comp_contDiffOn (hf.fderiv_of_isOpen e.open_target (by simp))
  refine hs.congr ?_
  intro y hy
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) y hy).contMDiffAt (e.open_target.mem_nhds hy)
  have hd := mfderiv_comp y (hH.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  ext vs
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H (e.symm y))
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y (vs 0)) = fderiv ℝ f y (vs 0)
  exact (congrArg (fun L : E →L[ℝ] ℝ => L (vs 0)) hd).symm

/-- Genuine smoothness of the actual original Hamiltonian tangent section.
No representative/smoothness/local-curve premise remains. -/
theorem hamiltonianVector_section_smooth (w : SymplecticForm E M) (H : M → ℝ)
    (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H) :
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).tangent) ∞
      (fun p => (⟨p,hamiltonianVector w H p⟩ : TangentBundle 𝓘(ℝ,E) M)) :=
  inverseContraction_smooth w (scalarForm H) (scalarForm_smooth H hH)

#print axioms scalarForm_smooth
#print axioms inverseContraction_smooth
#print axioms hamiltonianVector_section_smooth
end CannasHarness.Smooth.Ch18SmoothHamiltonianSection
